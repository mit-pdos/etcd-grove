/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M1's WAL component; H7-discard, 2026-12-09).** The WAL store's first-start steps on a WAL a
crashed earlier attempt left (`bootstrap.go:76-101` at etcd `94728676f`: `Exist`, and on `true` `Unsaved`, then
`Discard` or, WT-1, the `haveWAL` path to `Fatal`), served from the store's fresh arm (`walFreshK`) in its **probed**
phase (ledger "the fresh arm's probed phase", 2026-12-09):

- `walRWP`: code's probe witness, its half of the abstract state and of the handle's one-shot, and its quarter of the
  restart pins' name `γk` at the probed value `(i, [t], b, ic)` (`b = true` probed, `b = false` torn).
- `walStoreF_probe`: from code's unpinned witness (`walRWF … none`, whose quarter at `walUnpinV` finds the store
  unpinned), the store moves to the probed phase at the incarnation its WAL at rest holds (`walRestAt`), so that code
  can name it to `Exist`, `Unsaved` and `Discard`; or the generation has crashed.

Defs tier: definitions and lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalCreateOps

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc WalFs go_etcd_io.raft.v3
  go_etcd_io.etcd.server.v3.etcdserver

section probe
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **Code's probe witness** at the probed phase `(i, b, ic)` (`walFreshK`'s third arm): code's half of the abstract
state at a fresh phase `w` and of the handle's one-shot, unshot, and its quarter of `γk` at `(i, [t], b, ic)` (some tag
`t`). -/
def walRWP (γw γk γhw : GName) (w : WalAbs) (i : Nat) (b : Bool) (ic : w64 × w64) : IProp GF :=
  iprop(ghostVar γw (1 : Qp).half w ∗ walHdlP γhw ∗ ⌜∃ k : WalFresh, w.fresh? = some k⌝ ∗
    ∃ t : WalOp, ghostVar γk (1 : Qp).half.half (i, [t], b, ic))

instance walRWP_timeless (γw γk γhw : GName) (w : WalAbs) (i : Nat) (b : Bool) (ic : w64 × w64) :
    Timeless (walRWP (GF := GF) γw γk γhw w i b ic) := by
  unfold walRWP; infer_instance

/-- **The probe step** (ledger "the fresh arm's probed phase", 2026-12-09; any mask holding the store's): code's
unpinned witness and the store give code's probe witness at the incarnation `i` the store's WAL at rest holds
(`walRepC_restAt`), the store moved to its probed phase there (`walProbeC … true`, the WAL at rest unchanged); or, the
store crashed, `crashed` and the witness back. The tag is the probed value's (`[.drop 0]`); `ic` is unused (`0`). -/
theorem walStoreF_probe (a : WalA GF) (Q : WalAbs → IProp GF) [∀ w, Timeless (Q w)] (tok : IProp GF)
    [Timeless tok] (γw γk γhw : GName) (w : WalAbs) (E : CoPset) (hE : (↑walStoreN : CoPset) ⊆ E) :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ Q w)) tok ∗
      walRWF γw γk γhw w none ⊢ |={E}=>
      (∃ i : Nat, walRWP γw γk γhw w i true (W64 0, W64 0)) ∨
      (crashed (hC := hG.goose_localGS.goose_crashGS) ∗ walRWF γw γk γhw w none) := by
  iintro ⟨#Hinv, Hw⟩
  unfold walStore
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (⟨%w', Hw', Hrep, HQ⟩ | ⟨#Hcr, Ht⟩)
  rotate_left
  · imod Hclose $$ [Ht] with -
    · inext; iright; iframe Hcr Ht
    imodintro; iright; iframe Hcr Hw
  simp only [walRWF]
  icases Hw with ⟨Hg, Hp, %hfr, Hk⟩
  icases ghostVar_agree γw _ _ _ _ $$ Hg Hw' with %hw
  subst hw
  obtain ⟨k0, hk0⟩ := hfr
  iunfold walRepR at Hrep
  icases Hrep with (⟨%iw, %Hs, %dr, %ic', -, HK, -⟩ | ⟨%h, #HS, -, -⟩ | Hf)
  · iexfalso; iapply walClosedK_fresh a iw Hs dr ic' w k0 hk0 $$ HK
  · iexfalso; iapply walHdl_PS $$ [Hp HS]; iframe Hp HS
  iunfold walFreshK at Hf
  icases Hf with ⟨%k, %hk, Hp', Ht, (⟨Hc, Hk2, Hk4⟩ | ⟨%i', %b, %ic', Hk2, -, -⟩ | ⟨%i', %ic', %b', %t, Hk2, -, -⟩)⟩
  rotate_left
  · iexfalso
    icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    simp [walUnpinV] at he
  · iexfalso
    icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    simp [walUnpinV] at he
  icases (walRepC_restAt a w k hk).1 $$ Hc with ⟨%i, Hc⟩
  ihave Hk3 := (ghostVar_split_half γk (1 : Qp).half _).2 $$ [Hk4 Hk]
  · isplitl [Hk4]
    · iexact Hk4
    · iexact Hk
  ihave Hk1 := (ghostVar_split_half γk 1 _).2 $$ [Hk2 Hk3]
  · isplitl [Hk2]
    · iexact Hk2
    · iexact Hk3
  imod ghostVar_update ((i, [.drop ⟨W64 0, W64 0, W64 0⟩], true, (W64 0, W64 0)) : Nat × WalHist × Bool × (w64 × w64))
    γk _ $$ Hk1 with Hk1
  icases (ghostVar_split_half γk 1 _).1 $$ Hk1 with ⟨Hk2, Hk⟩
  icases (ghostVar_split_half γk (1 : Qp).half _).1 $$ Hk with ⟨Hk4, Hkc⟩
  imod Hclose $$ [Hw' Hp' Ht Hk2 Hk4 Hc HQ] with -
  · inext; ileft; iexists w
    iframe Hw' HQ
    unfold walRepR
    iright; iright
    unfold walFreshK
    iexists k
    iframe Hp' Ht
    isplitr
    · ipureintro; exact hk
    iright; iright
    iexists i, (W64 0, W64 0), true, (.drop ⟨W64 0, W64 0, W64 0⟩)
    iframe Hk2 Hk4
    simp only [walProbeC]
    iexact Hc
  imodintro
  ileft
  iexists i
  unfold walRWP
  iframe Hg Hp
  isplitr
  · ipureintro; exact ⟨k0, hk0⟩
  iexists (.drop ⟨W64 0, W64 0, W64 0⟩)
  iexact Hkc

end probe

end Robust
end EtcdGrove
end Perennial
