# SHA-256 in etcd's network deployment (#102)

The auth store calls `crypto/sha256.Sum256` before logging a token fingerprint.
The backup checker also needs this primitive. Perennial already models it.
`etcdNetExts` now includes `sha256Ext sha256NoFilter` after the clock, so that
the two callers can use the same extension. The deployment change itself
leaves both callers and their translation untouched.

The history starts empty and records inputs and results across machines.
A machine has no local hash state to recover. The real semantics and both
proof variants use `sha256_semantics sha256NoFilter`. The filter is always
true, so no result can exclude a run, even when two inputs have the same
hash. The name `Sha256NoCollision` in the statement closure comes from the
conditional in Perennial's `sha256Ctx`. No premise requires it. The primitive
uses the existing opaque function `sha256Hash` to supply 32 bytes.

## Statement comparison

Against the `7f9b35a1bde` base (same three statement closures as
`604ed2c73d3`), the landing queue's `RobClos3` traversal of types and
definition bodies gives the same change for all three roots.

| Root | Before | After |
| --- | ---: | ---: |
| `etcd_robust.spec` | 51,885 | 51,904 |
| `etcd_robust_nocrash.spec` | 51,886 | 51,905 |
| `k8s_robust.spec` | 59,792 | 59,811 |

The three existing definitions that change are `etcdNetExts`,
`etcdNetExtsInterp`, and `etcdNetExtsReal`. All 19 additions come from
Perennial's `GooseLang.Ext.Sha256.Impl` and `.Specs`. No definition drops
out. The environment conditions, crash assumptions, and workload choices
stay as they were.
