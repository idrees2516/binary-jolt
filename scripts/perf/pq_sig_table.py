#!/usr/bin/env python3
"""The post-quantum signature-guest proving benchmark, pretzel style.

`pq_sig_measure -- prove` was run once in the sweep and three more times per
guest, on the recorded sandbox (2 x Xeon threads, 4 GiB RAM, the workspace's
`ci` profile: opt-level 3, no LTO). This script turns the raw records into
the per-op table — mean, 95% confidence interval, and the CPU-time ratio
against the elliptic-curve baseline `cw-ed25519`, bootstrap-resampled.

Reproduce: see docs/reports/pq-hash-signatures.md.
"""

import math
import random

# prove_s samples per guest, in run order (sweep + three repeats).
PROVE_S = {
    "lean-agg": [0.53064628, 0.547364803, 0.524553891, 0.508535647],
    "slh-dsa-shake-128s": [0.622985143, 0.583143663, 0.589216694, 0.571773564],
    "quasi-strip-70": [6.262785599, 6.350682469, 6.200520005, 6.303050048],
    "quasi-cohort-187": [8.085981231, 8.068874249, 8.02215324, 8.101447493],
    "quasi-cohorts-374": [15.87752734, 15.668230162, 15.741692359, 15.883148096],
    "quasi-cohorts-561": [24.845087006, 24.454279083, 24.417094557, 24.483193311],
    "cw-slh-dsa": [13.936010234, 13.993628626, 13.956987749, 13.913431989],
    "slh-dsa-sha2-128s": [14.059291709, 14.18818723, 14.161618456, 14.002907501],
    "cw-simplex-cert": [36.650886246, 36.440386025, 36.521142391, 36.392642212],
    "cw-ed25519": [45.26394312, 45.214819245, 45.240679933, 45.075020327],
}
# witness_s samples (same runs).
WITNESS_S = {
    "lean-agg": [0.009318066, 0.008801227, 0.008594997, 0.009067559],
    "slh-dsa-shake-128s": [0.013544067, 0.011920102, 0.011809494, 0.012076488],
    "quasi-strip-70": [0.092575425, 0.094465295, 0.118290073, 0.098392784],
    "quasi-cohort-187": [0.144257825, 0.142597235, 0.160590205, 0.139498254],
    "quasi-cohorts-374": [0.424672234, 0.379298062, 0.406772279, 0.400812751],
    "quasi-cohorts-561": [0.550773698, 0.509853745, 0.504070010, 0.571480673],
    "cw-slh-dsa": [0.625050038, 0.629919626, 0.617049452, 0.629522161],
    "slh-dsa-sha2-128s": [0.619718793, 0.616761243, 0.602287717, 0.608077258],
    "cw-simplex-cert": [1.324040657, 1.181503937, 1.161024363, 1.171762809],
    "cw-ed25519": [1.356571391, 1.322945765, 1.296824836, 1.3545953],
}
# trace_s samples (same runs).
TRACE_S = {
    "lean-agg": [0.008058662, 0.007190855, 0.006897726, 0.00703298],
    "slh-dsa-shake-128s": [0.009484461, 0.009666441, 0.008557544, 0.009018117],
    "quasi-strip-70": [0.086778757, 0.086406417, 0.089316474, 0.088977028],
    "quasi-cohort-187": [0.137461612, 0.133064369, 0.116832474, 0.133274535],
    "quasi-cohorts-374": [0.256942265, 0.232626521, 0.235227288, 0.240847351],
    "quasi-cohorts-561": [0.346858162, 0.362117487, 0.327925868, 0.358793989],
    "cw-slh-dsa": [0.436021688, 0.434047248, 0.443059749, 0.442116116],
    "slh-dsa-sha2-128s": [0.457099006, 0.407164771, 0.419719448, 0.391745429],
    "cw-simplex-cert": [0.810256065, 0.818286338, 0.771146785, 0.814878039],
    "cw-ed25519": [1.054312746, 0.984210323, 0.957981968, 0.967126268],
}
# verify_s samples (same runs).
VERIFY_S = {
    "lean-agg": [0.004094619, 0.004122324, 0.004064555, 0.022948658],
    "slh-dsa-shake-128s": [0.004097317, 0.003976165, 0.020771561, 0.004040655],
    "quasi-strip-70": [0.004746608, 0.004571408, 0.004781583, 0.004629021],
    "quasi-cohort-187": [0.004659764, 0.004695864, 0.004621406, 0.004683854],
    "quasi-cohorts-374": [0.006610906, 0.005499202, 0.005485489, 0.005485502],
    "quasi-cohorts-561": [0.005863017, 0.005747123, 0.006248774, 0.005749672],
    "cw-slh-dsa": [0.00509775, 0.00505753, 0.015769079, 0.005116126],
    "slh-dsa-sha2-128s": [0.004977028, 0.005460077, 0.005048986, 0.005068884],
    "cw-simplex-cert": [0.007720323, 0.007672727, 0.007636815, 0.007634409],
    "cw-ed25519": [0.007754333, 0.00763622, 0.008401836, 0.007870638],
}
# Constants per guest: cycles, Keccak port calls, proof bytes, log_T, advice bytes.
CONST = {
    "lean-agg": (62060, 1048, 329856, 16, 10864),
    "slh-dsa-shake-128s": (72138, 2025, 329872, 17, 7864),
    "quasi-strip-70": (921093, 24011, 368712, 20, 3392),
    "quasi-cohort-187": (1295465, 31949, 380672, 21, 6008),
    "quasi-cohorts-374": (2495288, 63642, 402160, 22, 11960),
    "quasi-cohorts-561": (3695170, 95336, 413480, 22, 17912),
    "cw-slh-dsa": (6895165, 1, 421104, 23, 7864),
    "slh-dsa-sha2-128s": (6991130, 1, 418352, 23, 7864),
    "cw-simplex-cert": (9932753, 2, 494816, 24, 330),
    "cw-ed25519": (13260417, 4, 500496, 24, 264),
}
# What each guest verifies.
LABEL = {
    "lean-agg": "leanEthereum XMSS + SPHINCS aggregation (hash-based, Keccak-native)",
    "slh-dsa-shake-128s": "RustCrypto SLH-DSA-SHAKE-128s, FIPS 205 (hash-based, Keccak-native)",
    "quasi-strip-70": "QUASI striped qAttest, 70 parties f 23, 2 bytes a party (aggregate hash-based, Keccak-native)",
    "quasi-cohort-187": "QUASI cohort qAttest, 187 parties f 62, 1 byte a party (aggregate hash-based, Keccak-native)",
    "quasi-cohorts-374": "QUASI multi-cohort qAttest, 374 parties f 124, quorum 249, two cohorts (aggregate hash-based, Keccak-native)",
    "quasi-cohorts-561": "QUASI multi-cohort qAttest, 561 parties f 186, quorum 373, three cohorts (aggregate hash-based, Keccak-native)",
    "cw-slh-dsa": "commonware SLH-DSA-SHA2-128s batch (hash-based, software SHA-256)",
    "slh-dsa-sha2-128s": "RustCrypto SLH-DSA-SHA2-128s, FIPS 205 (hash-based, software SHA-256)",
    "cw-simplex-cert": "commonware simplex certificate (hash-based, software SHA-256)",
    "cw-ed25519": "commonware ed25519 ZIP-215 (elliptic-curve baseline)",
}
BASELINE = "cw-ed25519"
ORDER = ["lean-agg", "slh-dsa-shake-128s", "quasi-strip-70", "quasi-cohort-187",
         "quasi-cohorts-374", "quasi-cohorts-561",
         "cw-slh-dsa", "slh-dsa-sha2-128s", "cw-simplex-cert", "cw-ed25519"]


def mean(xs):
    return sum(xs) / len(xs)


def ci95(xs):
    """The t-interval, two-sided, 95%."""
    n = len(xs)
    m = mean(xs)
    if n < 2:
        return m, 0.0
    var = sum((x - m) ** 2 for x in xs) / (n - 1)
    # t(0.975, df) for df = n - 1; n = 4 -> 3.182446.
    t = {1: 12.706205, 2: 4.302653, 3: 3.182446, 4: 2.776445, 5: 2.570582}
    half = t.get(n - 1, 2.0) * math.sqrt(var / n)
    return m, half


def bootstrap_ratio(num, den, draws=10000, seed=0x5A0D5):
    """Percentile bootstrap of mean(num)/mean(den), resampling each sample."""
    rng = random.Random(seed)
    base = mean(den)
    stats = []
    for _ in range(draws):
        a = [rng.choice(num) for _ in num]
        b = [rng.choice(den) for _ in den]
        stats.append(mean(a) / mean(b))
    stats.sort()
    return mean(num) / base, stats[int(0.025 * draws)], stats[int(0.975 * draws)]


def main():
    rows = []
    base_cycles = CONST[BASELINE][0]
    for name in ORDER:
        cycles, keccak, proof, log_t, advice = CONST[name]
        pm, pci = ci95(PROVE_S[name])
        ratio, rlo, rhi = bootstrap_ratio(PROVE_S[name], PROVE_S[BASELINE])
        rows.append((name, LABEL[name], cycles, keccak, proof, log_t, advice,
                     pm, pci, ratio, rlo, rhi))
    print("| Guest | Verifies | Cycles | Keccak calls | log T | Advice B | "
          "Prove s (mean, 95% CI) | vs ed25519 | Proof B |")
    print("| --- | --- | ---: | ---: | ---: | ---: | --- | --- | ---: |")
    for (name, label, cycles, keccak, proof, log_t, advice,
         pm, pci, ratio, rlo, rhi) in rows:
        print(f"| `{name}` | {label} | {cycles:,} | {keccak:,} | {log_t} | "
              f"{advice:,} | {pm:.2f} ± {pci:.2f} | "
              f"{ratio:.3f}x [{rlo:.3f}, {rhi:.3f}] | {proof:,} |")
    print()
    print("| Guest | Trace s | Witness s | Verify s |")
    print("| --- | ---: | ---: | ---: |")
    for name in ORDER:
        tm, tci = ci95(TRACE_S[name])
        wm, wci = ci95(WITNESS_S[name])
        vm, vci = ci95(VERIFY_S[name])
        print(f"| `{name}` | {tm:.3f} ± {tci:.3f} | {wm:.3f} ± {wci:.3f} | "
              f"{1e3 * vm:.1f} ± {1e3 * vci:.1f} ms |")
    print()
    print(f"Baseline cycles: {base_cycles:,} (`{BASELINE}`); cycles ratio of "
          "each hash-based guest is printed in the report body.")


if __name__ == "__main__":
    main()
