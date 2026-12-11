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
-/
module

public import GeneratedProof.go_etcd_io.etcd.server.v3.config
public import Perennial.Golang.Theory.FloatRound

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

/-- **The lessor's condition on the configuration** (sealed): the minimum TTL Go computes
(`lease.minTTLOf`) non-negative and at most `MaxLeaseTTL` (`946080000`) seconds. `NewServer` checks
neither (its `ServerConfig` is taken as given; the wrapping product of huge values may even be
negative); the configuration etcd builds it from is validated by `embed.Config.Validate`
(`server/embed/config.go:981-991`: `TickMs > 0`, `0 < ElectionMs ≤ 50000`, `5·TickMs ≤ ElectionMs`,
and `ElectionTicks = ElectionMs / TickMs`, `:1204`), which bounds the minimum by `1.5 · 50000` ms, well
inside. A premise on the configuration, met at every deployment's clock (`lease.minTTLCfg_of`). -/
@[no_expose] def lease.minTTLCfg (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  0 ≤ sint.Z (lease.minTTLOf cfg) ∧ sint.Z (lease.minTTLOf cfg) ≤ 946080000 * 1000000000

/-- `lease.minTTLCfg` at the examples' clock (`TickMs = 100`, `ElectionTicks = 10`,
`examples/lib/etcdstart/common.go`): a minimum of `1.5e9` ns. -/
theorem lease.minTTLCfg_of (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (htk : cfg.TickMs' = W64 100) (het : cfg.ElectionTicks' = W64 10) : lease.minTTLCfg cfg := by
  unfold lease.minTTLCfg lease.minTTLOf; rw [htk, het]; decide

/-- **What `NewServer` takes from `lease.minTTLCfg`**: the bound on the minimum TTL it computes. -/
theorem lease.minTTLCfg_bound (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (h : lease.minTTLCfg cfg) :
    0 ≤ sint.Z (lease.minTTLOf cfg) ∧ sint.Z (lease.minTTLOf cfg) ≤ 946080000 * 1000000000 := h

/-- **The lessor's minimum `NewServer` computes is in `[0, MaxLeaseTTL]`**: `int64(math.Ceil(minTTL.Seconds()))`
of the minimum `minTTLOf cfg` (`hs`: `Seconds`'s spec, Perennial's; `hc`: `math.Ceil`'s; `hk`: the conversion's,
`wp_float64_to_int64`) is non-negative and at most `⌈946080000·10^9 / 10^9⌉ = 946080000`
(`ieee754.float64Trunc_ceil_seconds`). -/
theorem lease.minTTLsecs_le (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (h : lease.minTTLCfg cfg)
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

end slots

end EtcdGrove
end Perennial
