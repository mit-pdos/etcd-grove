/- Lean-first (no Rocq counterpart).

**DRAFT (etcd_safe D3 restart line, D3-2; `notes/etcd-restart-axioms-packet.md` §1.5): the keep-mode built part**
that `NewServer.specG_distK`'s success arm states (AR-1's fix (A), `/shared/tmp/ar1/verdict.md` §2; P5s's G2,
`notes/etcd-dist-p5s.md` §4). In keep mode the member's generation keeps the graceful stop's token `token γ.wal.stop`
in its crash slot (`srvDurKeep`), so the raft loop does not hold it: `rnWalTokLK` (`InvRaftNode.lean` since G2-1, which `raftNode.start` takes) is `rnWalTokL` without it, and
`srvBuiltGK` is `srvBuiltG` (`ServerOn.lean`) with `rnWalTokLK` in place of `rnWalTokL` and nothing else. Both are
weakenings of today's (`srvBuiltG_keep`): the in-process construction gives them, the stop's token set aside.

What is left to G2's keep-mode work, not here: the loop's escrow `rnDoneEsc` (inside `isRaftNode`) becomes the
keep mode's `rnDoneEscK`, and `newRaftNode`'s, `raftNode.start`'s, `run`'s and `Start`'s specs get their keep-mode
forms over `srvBuiltGK` (`onStop` leaving the records inside `rnDurInvK`, P5's `memberStop.law`). Once
`srvBuiltG` is mode-parametric there, this module goes. A definition only: no axiom, no proof of a spec.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ServerOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthCompRows

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The built part in keep mode** (see the file header): `srvBuiltG`'s rows, the loop's WAL share `rnWalTokLK`.
(T1-1, 2026-12-02) Written as `srvBuiltG` at the loop's share `LW := rnWalTokLK` (`srvBuiltG` takes it since then),
where it copied `srvBuiltG`'s rows with that one row changed: the same predicate. -/
def srvBuiltGK (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (NX : Prop := lease.leasesNoExpiry) : IProp GF :=
  srvBuiltG s γ ci TM E ρ γr Er γn b ai₀ c₀ x₀ N (rnWalTokLK γn (srvRAddr s)) NX

/-- `srvBuiltGK` is a weakening of `srvBuiltG`: the stop's token set aside. -/
theorem srvBuiltG_keep (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat) :
    srvBuiltG s γ ci TM E ρ γr Er γn b ai₀ c₀ x₀ N ⊢
      token γn.wal.stop ∗ srvBuiltGK s γ ci TM E ρ γr Er γn b ai₀ c₀ x₀ N := by
  unfold srvBuiltGK srvBuiltG
  iintro ⟨H1, H1b, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, Hwtl, Hrest⟩
  icases rnWalTokL_keep (GF := GF) γn (srvRAddr s) $$ Hwtl with ⟨Hs, Hwtl⟩
  iframe Hs H1 H1b H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 Hwtl Hrest

end defs

section bridge
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The keep-mode bridge** (G2-3's next, T1-1 2026-12-02): `start`'s construction premise in keep mode
(`isServerBuiltC` at the loop's share `rnWalTokLM true`, what `Start.spec` takes at `K = true`) from the keep-mode
built part, `srvBuildGap` and the stop's slot: `isServerBuiltC_of_gap` at `LW := rnWalTokLK`. -/
theorem isServerBuiltC_of_gapK (γa : auth.AuthNames) (s : Loc) (γ : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF)
    (γn : RNNames GF) (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (hC : E.authMode = (AuthC.on γa).mode) :
    srvBuiltGK s γ ci TM E ρ γr Er γn b ai₀ c₀ x₀ N ∗ srvBuildGap s γn γr.cursor ai₀ at₀ ∗
        srvStop.slot s E γn Er ⊢
      isServerBuiltC (.on γa) s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N (rnWalTokLM true γn (srvRAddr s)) :=
  isServerBuiltC_of_gap γa s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N (rnWalTokLK γn (srvRAddr s)) hC

end bridge

end EtcdGrove
end Perennial

end
