/- Lean-first (no Rocq counterpart).

# What the crash cluster start reads off a member's share (etcd_safe D6 T7)

`memberShareD_ok`, `memberShares_ok`: the start's `ClusterOk` read off a member's share (pure, the share kept): what
the member's crash boot takes of the names (`clusterStartDC`'s post is not widened: its every member's share has it).
The crash cluster start itself is `clusterStartDCC_R` (`robust/ThmA.lean`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberCrashBoot

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section share
variable {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
  [GoGlobalContext] [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

/-- A member's share keeps its names' `ClusterOk` (pure; the share kept). -/
theorem memberShareD_ok (c : ClusterNames) (lm : lease.Mode) (d : Deployment) (ps : List w64)
    (ctxs : List (List w8)) (boot : List LogEntry) (i : Nat)
    (Addr : IProp GF := memberAddrD c d i) :
    memberShareD (GF := GF) c lm d ps ctxs boot i Addr ⊢
      memberShareD (GF := GF) c lm d ps ctxs boot i Addr ∗
        ⌜∃ cret : Nat, ClusterOk c ps boot lm cret d.ids d.cfg.auth⌝ := by
  iintro Hs
  iunfold memberShareD at Hs
  icases Hs with ⟨%cret, %Hok, Hr⟩
  isplitl [Hr]
  · iunfold memberShareD
    iexists cret
    isplitr
    · ipureintro; exact Hok
    iexact Hr
  · ipureintro; exact ⟨cret, Hok.1⟩

/-- The members' shares keep their names' `ClusterOk` (pure, when there is a member). -/
theorem memberShares_ok (c : ClusterNames) (lm : lease.Mode) (d : Deployment) (ps : List w64)
    (ctxs : List (List w8)) (boot : List LogEntry) (ms : List Member)
    (Addr : Nat → IProp GF := fun i => memberAddrD c d i) :
    ([∗list] i ↦ _m ∈ ms, memberShareD (GF := GF) c lm d ps ctxs boot i (Addr i)) ⊢
      ([∗list] i ↦ _m ∈ ms, memberShareD (GF := GF) c lm d ps ctxs boot i (Addr i)) ∗
        ⌜ms ≠ [] → ∃ cret : Nat, ClusterOk c ps boot lm cret d.ids d.cfg.auth⌝ := by
  cases ms with
  | nil =>
    iintro Hs
    isplitl [Hs]
    · iexact Hs
    · ipureintro; intro h; exact absurd rfl h
  | cons m ms =>
    iintro Hs
    ihave Hs := BigSepL.bigSepL_cons.1 $$ Hs
    icases Hs with ⟨H0, Hr⟩
    ihave H0 := memberShareD_ok c lm d ps ctxs boot 0 (Addr 0) $$ H0
    icases H0 with ⟨H0, %Hok⟩
    isplitl [H0 Hr]
    · iapply BigSepL.bigSepL_cons.2
      iframe H0 Hr
    · ipureintro; intro _; exact Hok

end share

end etcd_dist
end EtcdGrove
end Perennial

end
