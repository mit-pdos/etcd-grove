/-
**The lessor's condition on the server's configuration** (2026-12-09, coordinator-E #84 7553499780;
the lease-TTL bound, design (a)). Lean-first.

`NewServer` builds the lessor with `MinLeaseTTL: int64(math.Ceil(minTTL.Seconds()))`, where
`minTTL := time.Duration((3*cfg.ElectionTicks)/2) * heartbeat` and `heartbeat :=
time.Duration(cfg.TickMs) * time.Millisecond` (`server.go:326,354,359`), both wrapping. The lessor's
stored TTLs are bounded by `MaxLeaseTTL` only if that minimum is (`lease.lessorCfg`): this module's
`lease.minTTLCfg` asks the duration Go computes to be non-negative and at most `MaxLeaseTTL`
(`946080000`, lease-fix12's) seconds, so that its ceiling in seconds is in `[0, MaxLeaseTTL]`
(`ieee754.float64Trunc_ceil_seconds`): the bound the lessor's `NewLessor` takes, whose `Promote`
needs the lower side too (r40, #84 7559695191). It
is sealed (`etc/import-all.txt`), as `raftNode.bootCfg`: the `NewServer` specs and `MemberDir.cfgOk`
name it only, and its users take its one law, `lease.minTTLCfg_bound`. Every deployment's clock
(`TickMs = 100`, `ElectionTicks = 10`: a minimum of 1.5 s) meets it (`lease.minTTLCfg_of`).

(#90, the promise ghost's S3b, ruling (a) of coordinator-E, #84 7585599665; pg4) It also ties the configuration to
the cluster's lease timing constants (`KVNames.lt`'s `D` and `mt`, which the specs pass as `ρ.rd.kv.lt.D`,
`ρ.rd.kv.lt.mt`): the promotion's extension `LeasePromoteExtensionOrDefault()` (`config.leaseD`) is `D`, and the
exact ceiling in seconds of the minimum TTL (`lease.minTTLSecsOf`) is `mt`. The latter is stated in the
configuration's own terms only: that the lessor's minimum (`int64(math.Ceil(minTTL.Seconds()))`, in floating
point) is that ceiling needs an exact `Duration.Seconds` spec (ruling (b), Perennial `exact-seconds-ceil`, queued).
-/
module

public import GeneratedProof.go_etcd_io.etcd.server.v3.config
public import Perennial.Golang.Theory.FloatRound
public import Proof.go_etcd_io.etcd.server.v3.config.LeaseWindow

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

section slots
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]

/-- **The minimum lease TTL Go computes from the configuration**, in nanoseconds:
`time.Duration((3*cfg.ElectionTicks)/2) * (time.Duration(cfg.TickMs) * time.Millisecond)`, wrapping
(Go's `int` division truncates toward zero). -/
def lease.minTTLOf (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : w64 :=
  BitVec.sdiv (W64 3 * cfg.ElectionTicks') (W64 2) * (cfg.TickMs' * W64 1000000)

/-- **The exact ceiling in seconds of the minimum TTL Go computes** (`⌈minTTLOf cfg / 10^9⌉`, at a non-negative
minimum): the configuration's minimum lease TTL in seconds, in exact arithmetic (Go's float computation is
`lease.minTTLsecs_le`'s). -/
def lease.minTTLSecsOf (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : w64 :=
  W64 ((sint.Z (lease.minTTLOf cfg) + 999999999) / 1000000000)

/-- **The lessor's condition on the configuration** (sealed): the minimum TTL Go computes
(`lease.minTTLOf`) non-negative and at most `MaxLeaseTTL` (`946080000`) seconds; (pg4, ruling (a)) the promotion's
extension `config.leaseD` the cluster's `D`, and the minimum's exact ceiling in seconds the cluster's `mt`. `NewServer` checks
neither (its `ServerConfig` is taken as given; the wrapping product of huge values may even be
negative); the configuration etcd builds it from is validated by `embed.Config.Validate`
(`server/embed/config.go:981-991`: `TickMs > 0`, `0 < ElectionMs ≤ 50000`, `5·TickMs ≤ ElectionMs`,
and `ElectionTicks = ElectionMs / TickMs`, `:1204`), which bounds the minimum by `1.5 · 50000` ms, well
inside. (#90 pg58, ledger 2026-12-11 pg58 (2)) The minimum below `2^53` ns (about 104 days), where Go's
`Duration.Seconds` is exact enough that its ceiling is `minTTLSecsOf` (`lease.minTTLsecs_eq`). A premise on the
configuration, met at every deployment's clock (`lease.minTTLCfg_of`). (#90 T1, coordinator-E #84 7641444073) The
minimum positive, so that the lessor's minimum TTL `mt` is at least one second (`lease.minTTLCfg_mt_pos`): every running
member's (raft refuses `ElectionTicks < 2`; `TickMs = 0` never ticks;
`nonissues/etcd-lease-renew-zero-ttl-at-zero-min-ttl.md`). -/
@[no_expose] def lease.minTTLCfg (D : Int) (mt : w64) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    Prop :=
  0 ≤ sint.Z (lease.minTTLOf cfg) ∧ sint.Z (lease.minTTLOf cfg) ≤ 946080000 * 1000000000 ∧
    sint.Z (config.leaseD cfg.LeasePromoteExtension') = D ∧ lease.minTTLSecsOf cfg = mt ∧
    sint.Z (lease.minTTLOf cfg) < 2 ^ 53 ∧ 0 < sint.Z (lease.minTTLOf cfg)

/-- `lease.minTTLCfg` at the examples' clock (`TickMs = 100`, `ElectionTicks = 10`,
`examples/lib/etcdstart/common.go`): a minimum of `1.5e9` ns, whose ceiling is `2` s, and the promotion's
extension unset (`LeasePromoteExtensionOrDefault()` is one second), at the cluster's constants `D = 10^9`,
`mt = 2` (every deployment's, `LeaseTimeNames`' defaults). -/
theorem lease.minTTLCfg_of (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (htk : cfg.TickMs' = W64 100) (het : cfg.ElectionTicks' = W64 10)
    (hx : cfg.LeasePromoteExtension' = W64 0) {D : Int} {mt : w64} (hD : D = 1000000000) (hmt : mt = W64 2) :
    lease.minTTLCfg D mt cfg := by
  unfold lease.minTTLCfg lease.minTTLSecsOf lease.minTTLOf config.leaseD; rw [htk, het, hx, hD, hmt]; decide

/-- **What `NewServer` takes from `lease.minTTLCfg`**: the bound on the minimum TTL it computes. -/
theorem lease.minTTLCfg_bound {D : Int} {mt : w64} (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (h : lease.minTTLCfg D mt cfg) :
    0 ≤ sint.Z (lease.minTTLOf cfg) ∧ sint.Z (lease.minTTLOf cfg) ≤ 946080000 * 1000000000 := ⟨h.1, h.2.1⟩

/-- **The configuration's promotion extension is the cluster's `D`** (`lease.minTTLCfg`'s tie). -/
theorem lease.minTTLCfg_D {D : Int} {mt : w64} (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (h : lease.minTTLCfg D mt cfg) : sint.Z (config.leaseD cfg.LeasePromoteExtension') = D := h.2.2.1

/-- (#90 pg77 (d), approved #84 7613089422) **The cluster's `D` is positive**: it is the configuration's promotion
extension `config.leaseD`, positive by its `if` (`config.leaseD_pos`). -/
theorem lease.minTTLCfg_D_pos {D : Int} {mt : w64} (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (h : lease.minTTLCfg D mt cfg) : 0 < D := by
  rw [← h.2.2.1]; exact config.leaseD_pos _

/-- **The configuration's minimum TTL's exact ceiling in seconds is the cluster's `mt`** (`lease.minTTLCfg`'s
tie; not yet the lessor's minimum, which Go computes in floating point: ruling (b)). -/
theorem lease.minTTLCfg_mt {D : Int} {mt : w64} (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (h : lease.minTTLCfg D mt cfg) : lease.minTTLSecsOf cfg = mt := h.2.2.2.1

/-- (#90 T1, coordinator-E #84 7641444073) **The cluster's `mt` is at least one second**: the exact ceiling in seconds
of a positive minimum below `2^53` ns. -/
theorem lease.minTTLCfg_mt_pos {D : Int} {mt : w64} (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (h : lease.minTTLCfg D mt cfg) : 1 ≤ sint.Z mt := by
  unfold lease.minTTLCfg at h
  obtain ⟨-, -, -, hmt, hd53, hpos⟩ := h
  rw [← hmt]; unfold lease.minTTLSecsOf
  generalize sint.Z (lease.minTTLOf cfg) = x at hd53 hpos ⊢
  have h1 : 1 ≤ (x + 999999999) / 1000000000 := by omega
  have h2 : (x + 999999999) / 1000000000 ≤ 2 ^ 53 := by omega
  generalize (x + 999999999) / 1000000000 = n at h1 h2 ⊢
  word

/-- **The lessor's minimum `NewServer` computes is in `[0, MaxLeaseTTL]`**: `int64(math.Ceil(minTTL.Seconds()))`
of the minimum `minTTLOf cfg` (`hs`: `Seconds`'s spec, Perennial's; `hc`: `math.Ceil`'s; `hk`: the conversion's,
`wp_float64_to_int64`) is non-negative and at most `⌈946080000·10^9 / 10^9⌉ = 946080000`
(`ieee754.float64Trunc_ceil_seconds`). -/
theorem lease.minTTLsecs_le {D : Int} {mt : w64} (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (h : lease.minTTLCfg D mt cfg)
    {secs ceil k : w64}
    (hs : ∃ s m, ieee754.binary64.decode secs = .finite s m ∧
        (0 ≤ sint.Z (lease.minTTLOf cfg) →
          (((sint.Z (lease.minTTLOf cfg)).tdiv 1000000000 : Int) : Rat) ≤ ieee754.signed s m ∧
          ieee754.signed s m ≤ (((sint.Z (lease.minTTLOf cfg)).tdiv 1000000000 : Int) : Rat) + 1) ∧
        (sint.Z (lease.minTTLOf cfg) < 0 →
          (((sint.Z (lease.minTTLOf cfg)).tdiv 1000000000 : Int) : Rat) - 1 ≤ ieee754.signed s m ∧
          ieee754.signed s m ≤ (((sint.Z (lease.minTTLOf cfg)).tdiv 1000000000 : Int) : Rat)) ∧
        ((sint.Z (lease.minTTLOf cfg)).tmod 1000000000 = 0 →
          ieee754.signed s m = (((sint.Z (lease.minTTLOf cfg)).tdiv 1000000000 : Int) : Rat)))
    (hc : ieee754.binary64.decode ceil = (ieee754.binary64.decode secs).ceil)
    (hk : ∀ n, float64Trunc ceil = some n → -2 ^ 63 ≤ n → n < 2 ^ 63 → k = W64 n) :
    0 ≤ sint.Z k ∧ sint.Z k ≤ 946080000 := by
  obtain ⟨hd0, hd1⟩ := lease.minTTLCfg_bound cfg h
  obtain ⟨s, m, hf, hpos, -, hwh⟩ := hs
  obtain ⟨h1, h2⟩ := hpos hd0
  have hdmax : sint.Z (lease.minTTLOf cfg) < 2 ^ 63 := by omega
  obtain ⟨n, hn, hn1, hn2, hn3, hn4⟩ := ieee754.float64Trunc_ceil_seconds hd0 hdmax hf h1 h2 hwh hc
  rw [hk n hn hn3 hn4]
  have ht : 0 ≤ (sint.Z (lease.minTTLOf cfg)).tdiv 1000000000 := Int.tdiv_nonneg hd0 (by decide)
  have hn0 : 0 ≤ n := by omega
  have hnm : n ≤ 946080000 := by omega
  have hz : sint.Z (W64 n) = n := by
    generalize n = n' at hn0 hnm ⊢
    word
  rw [hz]
  exact ⟨hn0, hnm⟩

/-- **The lessor's minimum `NewServer` computes is the cluster's `mt`** (#90 pg58, ledger 2026-12-11 pg58 (3)):
`int64(math.Ceil(minTTL.Seconds()))` of the minimum `minTTLOf cfg` (`hs`: `Seconds`'s spec, Perennial's, with its
fourth conjunct, strictly above the whole seconds off them; `hc`: `math.Ceil`'s; `hk`: the conversion's) is its
exact ceiling in seconds (`ieee754.float64Trunc_ceil_seconds_exact`, below `2^53` ns), which `lease.minTTLCfg` ties
to `mt`. -/
theorem lease.minTTLsecs_eq {D : Int} {mt : w64} (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (h : lease.minTTLCfg D mt cfg)
    {secs ceil k : w64}
    (hs : ∃ s m, ieee754.binary64.decode secs = .finite s m ∧
        (0 ≤ sint.Z (lease.minTTLOf cfg) →
          (((sint.Z (lease.minTTLOf cfg)).tdiv 1000000000 : Int) : Rat) ≤ ieee754.signed s m ∧
          ieee754.signed s m ≤ (((sint.Z (lease.minTTLOf cfg)).tdiv 1000000000 : Int) : Rat) + 1) ∧
        (sint.Z (lease.minTTLOf cfg) < 0 →
          (((sint.Z (lease.minTTLOf cfg)).tdiv 1000000000 : Int) : Rat) - 1 ≤ ieee754.signed s m ∧
          ieee754.signed s m ≤ (((sint.Z (lease.minTTLOf cfg)).tdiv 1000000000 : Int) : Rat)) ∧
        ((sint.Z (lease.minTTLOf cfg)).tmod 1000000000 = 0 →
          ieee754.signed s m = (((sint.Z (lease.minTTLOf cfg)).tdiv 1000000000 : Int) : Rat)) ∧
        (0 ≤ sint.Z (lease.minTTLOf cfg) → sint.Z (lease.minTTLOf cfg) < 2 ^ 53 →
          (sint.Z (lease.minTTLOf cfg)).tmod 1000000000 ≠ 0 →
          (((sint.Z (lease.minTTLOf cfg)).tdiv 1000000000 : Int) : Rat) < ieee754.signed s m))
    (hc : ieee754.binary64.decode ceil = (ieee754.binary64.decode secs).ceil)
    (hk : ∀ n, float64Trunc ceil = some n → -2 ^ 63 ≤ n → n < 2 ^ 63 → k = W64 n) :
    k = mt := by
  unfold lease.minTTLCfg at h
  obtain ⟨hd0, hd1, -, hmt, hd53, -⟩ := h
  obtain ⟨s, m, hf, hpos, -, hwh, hgt⟩ := hs
  obtain ⟨-, h2⟩ := hpos hd0
  have hn := ieee754.float64Trunc_ceil_seconds_exact hd0 hf h2 hwh (hgt hd0 hd53) hc
  rw [hk _ hn (by omega) (by omega), ← hmt]
  unfold lease.minTTLSecsOf; rfl

end slots

end EtcdGrove
end Perennial
