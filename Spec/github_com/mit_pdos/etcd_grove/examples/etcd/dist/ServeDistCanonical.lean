/- Lean-first (no Rocq counterpart).

**DRAFT (the one-spec plan, `notes/etcd-one-spec-plan.md` §3; CS-2 2026-12-02): the canonical dist `Serve` spec**
`Serve_dist.specCanon`: `Serve_dist.spec`'s text with the member's lessor name `γl` a binder (option (3), AR-2), tied
to the view's `Γ.ls mid` only where an axiom can read it, `Γ.auth = true ∨ Γ.kv.lm ≠ .none` (**Condition L**, in
the spec's docstring with its dependencies, AR-6's S1), and the k8s line's guard `Γ.auth = true → grpcRepliesFit`
(KC-9, `k8s-crash-scope/2026-12-01`'s `ServeDist.lean`; AR-5's caveat, extended by AR-6's S2). **Condition C** (in
the docstring too) stays. **A definition only: no axiom asserts it; `Serve_dist.wp_proof` (a theorem since 2026-12-19) is not stated over it.** Today's
`Serve_dist.spec` is the instance `γl := Γ.ls mid`, `K := false` under `leasePeersOk` (`Serve_dist.specCanon_inst`, proved below;
`specCanon` premises `leasePeersOk` since 2026-12-10, coordinator-E #92 7587499593: false of Go without it); the auth-off row
takes the member at a keep mode `K` (`etcdstart.memberUpLK K`, P4-9: a crash boot's `Start` runs at `K = true`); `Serve_distR.spec` is
the instance at auth off and `.none` (not restated here).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.S2Interim
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Defs
public import Proof.google_golang_org.grpc.InvGrpc
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MemberLessor
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeDist

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`Serve(s, a)` on a member machine, at the member's lessor name `γl`** (DRAFT; see the file header).

**Condition L** (the lessor tie's gate, AR-2's option (3); AR-6's S1): no axiom may read `Γ.ls`/`Γ.au` at auth off and
lease mode `.none`, so the tie `γl = Γ.ls mid` is required only at `Γ.auth = true ∨ Γ.kv.lm ≠ .none`. It rests on:
`kvCongr` keeps `lm` (the view's lease mode is the member's, `kvCongr ρ.rd.kv Γ.kv`); `lease.bootCfg` forces
`lm = m` (the construction's lease mode is the view's); the table has no lawless entry (the axiom `etcdSvcRest`, since
#84 part 2 AO3 an auth-on view's `LeaseTimeToLive` only, went with TTL, 2026-12-07), and the auth-on entries (`etcdSvcOn`,
`LeaseTimeToLive`'s included) read `Γ.ls mid`/`Γ.au mid` only at `Γ.auth = true`, where the tie is required; and no client view or share that
reads `Γ.ls` is ungated. A change that breaks any of these (a lease axiom at `.none`, mode-agnostic lease axioms,
`kvCongr` dropping `lm`, an auth-on entry read at `Γ.auth = false`, an ungated reader of `Γ.ls`) re-reviews this gate.

**Condition C**: auth-on serving needs `memberUpOnL … (Γ.au mid)`, whose names need `authNamesFreshD` at
`[bootState]`, so restarted auth-on members remain outside this spec (a scope edge, not a soundness issue).

Open (AR-6's S4, about the approved `Serve_dist` as much as this draft): mixed clusters, where an auth-off and an
auth-on member share raft names. If one could be built, an auth-on member's committed `AuthEnable` would falsify the
auth-off member's never-refusing KV entries in real etcd; AR-6 believes the merged `kvInv` cannot hold at both
auth settings (`au = false` and `au = true`) over one raft log's ghost state (unverified). -/
abbrev Serve_dist.specCanon : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)]
    [π : NetProtoGS] (s : Loc) (a : GoString) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (mid : w64) (Γ : DistView) (wl : Option KVWl)
    -- (option (3), AR-2) the member's lessor name, free; tied to the view's where an axiom reads it (Condition L)
    (γl : GName)
    -- (P4-9, decided by etcd-grove-03 2026-12-02) the run's keep mode: the auth-off member's stop right is at
    -- `Start`'s request `srvStopReqK K` (`etcdstart.memberUpLK`); a crash boot starts at `K = true`
    -- (#102 item 6, 2026-12-22) and whether the stop right's request carries the WAL's stop claim (`false` at a crash boot
    -- whose `NewServer` is lent)
    (K wt : Bool),
  (Γ.auth = true ∨ Γ.kv.lm ≠ .none → γl = Γ.ls mid) →
  -- with auth on, distinct auth names per member (the lease review's form; redundant given the tie below;
  -- guarded, re-review C's N2)
  (Γ.auth = true → ∀ a b : w64, Γ.au a = Γ.au b → a = b) →
  -- (hServe, coordinator-E #92 7587499593) the peers' lease protocol: a follower's `LeaseTimeToLive` forwards to the
  -- leader's peer URLs in every auth setting and lease mode (`server/etcdserver/v3_server.go:637-697` at the fork
  -- `94728676f`), and panics on a `200` without a response (`issues/etcd-leasehttp-timetolive-nil-response-panic.md`);
  -- without this premise the spec is false of Go. The top level has it (`EtcdEnv.leasePeers`).
  leasePeersOk →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
      zapLoggerOk lg ∗
      -- (KC-9, 2026-12-02) the replies' size premise with auth on only: with auth off every request reaches
      -- the member through `etcdKvSvc` (flat transactions only, `TxnModel.plain`) or an auth-off `*_dist` axiom,
      -- so a reply holds at most `MaxTxnOps` (128) copies of the store's contents, under the quota beside:
      -- far below `grpcReplyMax`; with auth on `Txn_CommitOn_dist` admits nested transactions, whose replies
      -- can exceed it (`grpcRepliesFit`'s doc). Must return unguarded if an auth-off entry admits nesting.
      -- (AR-5's caveats, `/shared/tmp/ar5/verdict.md`.) C1: the bound rests on three constants that
      -- `examples/etcd/dist/server/server.go`'s `serverConfig` fixes: `MaxTxnOps` = 128, `MaxRequestBytes` =
      -- 1.5 MiB, and the default 2 GiB backend quota (none set). The premise returns, unguarded, if any of
      -- them becomes a deployment parameter. C2: the store the quota bounds can still grow past it (unchecked
      -- DeleteRange/Compact/LeaseRevoke tombstones, bbolt's file growth by up to 1 GiB, batched writes not yet
      -- committed: about 32 GiB in all), and a Watch reply batches up to 1000 revisions with `prevKv`; so a
      -- reply is below about 2^44 to 2^46 bytes (128 · 32 GiB = 2^42 for a transaction, 1000 · 2 · 32 GiB for
      -- a watch batch), still below `grpcReplyMax` = 2^48. C3: soundness also rests on grpc's `grpcCliPI`
      -- staying opaque (no client sends raw bytes to the address) and on every defined entry's replies being
      -- covered: the auth-on entries (`etcdSvcOn`, AO3) are served at `Γ.auth = true`, where `grpcRepliesFit` is
      -- premised; and a law for an auth-off Maintenance or Auth method must be
      -- re-checked against this bound.
      -- (AR-6's S2, 2026-12-02) The guard also covers the incarnations this spec serves beyond `Serve_dist.spec`'s:
      -- auth-off restarts and later first starts (at their own `γl`). The argument is the same: the quota is checked
      -- when an entry is proposed and replay re-applies the same entries, so the store stays under the quota across a
      -- restart; AR-5's C1 (the three `serverConfig` constants) still applies.
      ⌜v3rpc.ServerMethodSets ∧ apply.backendUnderQuota ∧ (Γ.auth = true → grpcRepliesFit) ∧ srvLevels (GF := GF) ∧
        kvCongr ρ.rd.kv Γ.kv ∧
          (Γ.auth = false ∨ (ρ.rd.kv.hist = Γ.kv.hist ∧ Γ.cl = some ρ.rd.raft.raft.cl))⌝ ∗
      -- the member's auth names `Γ.au mid` (auth on), its lessor `Γ.ls mid`, its lease mode `Γ.kv.lm`
      (if Γ.auth then etcdstart.memberUpOnL s ρ E₀ lg γn mid (Γ.au mid) Γ.kv.lm γl
        else etcdstart.memberUpLK K s ρ E₀ lg γn mid Γ.kv.lm γl wt) ∗
      -- (FIT (A) step 2, #81) the cluster's KV workload: auth off, its pin; on, none
      kvWlIsM Γ.auth Γ.kv wl ∗
      etcdAddrAtW (Gg := hG.goose_globalGS) a Γ wl mid }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve)) (Val #s))
      (Val #a))
  {{ (err : GoInterface), RET #err; True }}

/-- **`Serve(s, a)` on an auth-off member in lease mode `.none` with no workload: theorem A's instance of
`Serve_dist.specCanon`** (hServe, coordinator-E #92 7587361108; ledger 2026-12-10). Theorem A (`member_crash_boot_R`,
`member_crash_boot`) serves only there: the cluster view `c.view false` (auth off), its lease mode `.none`
(`memberClOk`), workload `none`, keep mode `K = true` at a crash boot, and the lessor name its `NewServer` step chose.
`specCanon` stays the one canonical spec: this is its instance (`Serve_dist.specCanon_instOffNone`), with the auth
setting, the lease mode and the workload premises in place of substitutions, so the text is `specCanon`'s, and with two
deployment premises from the top level's `EtcdEnv` (`repliesFit`, `leasePeers`):
* `grpcRepliesFit` unconditionally (E's ruling 2, option (ii); `specCanon` premises it at auth on only): the auth-off
  route builds `grpcServeTokAt` from it;
  it leaves this precondition once `grpcRepliesBounded` is proved for the auth-off table (#81 W8, FIT steps 5-6);
* `leasePeersOk` (#92 7587456267, approved 7587499593; `specCanon` premises it too): the `.none` table keeps
  `LeaseTimeToLive`, and a follower's `leaseTimeToLive`
  forwards to the leader's peer URLs in every lease mode (`server/etcdserver/v3_server.go:637-697` at the fork
  `94728676f`), the path `leasePeersOk` covers (`issues/etcd-leasehttp-timetolive-nil-response-panic.md`).
The lessor name `γl` is free: Condition L's gate is vacuous here (`Γ.auth = false`, `Γ.kv.lm = .none`), and the `.none`
lease entries name no lessor (`etcdLeaseSvc_none_indep`). -/
abbrev Serve_dist.specCanonOffNone : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)]
    [π : NetProtoGS] (s : Loc) (a : GoString) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (mid : w64) (Γ : DistView) (γl : GName) (K wt : Bool),
  Γ.auth = false → Γ.kv.lm = .none → leasePeersOk →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
      zapLoggerOk lg ∗
      ⌜v3rpc.ServerMethodSets ∧ apply.backendUnderQuota ∧ grpcRepliesFit ∧ srvLevels (GF := GF) ∧
        kvCongr ρ.rd.kv Γ.kv⌝ ∗
      etcdstart.memberUpLK K s ρ E₀ lg γn mid Γ.kv.lm γl wt ∗
      kvWlIsM Γ.auth Γ.kv none ∗
      etcdAddrAtW (Gg := hG.goose_globalGS) a Γ none mid }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve)) (Val #s))
      (Val #a))
  {{ (err : GoInterface), RET #err; True }}

end spec

section corollaries
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **Today's `Serve_dist.spec` is the canonical one at `γl := Γ.ls mid` and `K := false`, under `leasePeersOk`**, which the
axiom's text lacks and `specCanon` premises (coordinator-E #92 7587499593; `spec_of_split` takes it too) (the gate holds by `rfl`;
the unconditional `grpcRepliesFit` gives the guarded one; `memberUpL` is `memberUpLK false`, `etcdstart.memberUpL_K`). -/
theorem Serve_dist.specCanon_inst (hlp : leasePeersOk) (h : Serve_dist.specCanon (GF := GF) (hG := hG)) :
    Serve_dist.spec (GF := GF) (hG := hG) := by
  intro _ _ π s a ρ E₀ lg γn mid Γ wl Hau
  wp_start_folded as Hpre
  icases Hpre with ⟨Hz, %Hp, Hm, #Hpin, Ha⟩
  unfold callerSupplied
  iapply (h s a ρ E₀ lg γn mid Γ wl (Γ.ls mid) false true (fun _ => rfl) Hau hlp) $$ [Hz Hm Ha]
  · isplitr; · iassumption
    iframe Hz Ha Hpin
    isplitr
    · ipureintro
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Hp
      exact ⟨h1, h2, fun _ => h3, h4, h5, h6⟩
    cases Γ.auth
    · simp only [Bool.false_eq_true, ↓reduceIte]
      iapply etcdstart.memberUpL_K $$ Hm
    · simp only [↓reduceIte]
      iexact Hm
  iintro !> %err -
  iapply HΦ
  ipureintro; trivial

/-- **Theorem A's `Serve` is the canonical one at auth off, lease mode `.none`, no workload** (the gate and the
auth-on names' premise are vacuous; the guarded `grpcRepliesFit` is given). -/
theorem Serve_dist.specCanon_instOffNone (h : Serve_dist.specCanon (GF := GF) (hG := hG)) :
    Serve_dist.specCanonOffNone (GF := GF) (hG := hG) := by
  intro _ _ π s a ρ E₀ lg γn mid Γ γl K wt hA hlm hlp
  wp_start_folded as Hpre
  icases Hpre with ⟨Hz, %Hp, Hm, #Hpin, Ha⟩
  iapply (h s a ρ E₀ lg γn mid Γ none γl K wt
    (fun h' => False.elim (h'.elim (fun h'' => by rw [hA] at h''; cases h'') (fun h'' => h'' hlm)))
    (fun h' => by rw [hA] at h'; cases h') hlp) $$ [Hz Hm Ha]
  · isplitr; · iassumption
    iframe Hz Ha Hpin
    isplitr
    · ipureintro
      obtain ⟨h1, h2, h3, h4, h5⟩ := Hp
      exact ⟨h1, h2, fun _ => h3, h4, h5, Or.inl hA⟩
    rw [hA]
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Hm
  iintro !> %err -
  iapply HΦ
  ipureintro; trivial

end corollaries

end etcd_dist
end EtcdGrove
end Perennial
