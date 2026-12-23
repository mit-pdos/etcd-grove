/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Proof/github_com/hashicorp/raft/FutBase.lean (241f27e).
-/
/-
Stage 2 (API): `init` and `respond` on any `*deferError` (the futures' calls are promoted: made on
the `deferError` they embed), with no callee's spec as a hypothesis.
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.core.Laws

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.Assumptions]

open github_com.hashicorp.raft proto

namespace github_com.hashicorp.raft.futProof

/-- `d.init()` on the `*deferError` `d`: makes the answer channel for an answer predicate `Q`. -/
theorem _root_.Perennial.github_com.hashicorp.raft.deferError.init.wp_proofQ (d : Loc) (Q : GoInterface → IProp GF) (ch0 : Loc) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ∗
     d.[deferError, go!"errCh"] ↦ ch0 }}
    (App (Val (d @!! go.GoType.PointerType deferError.ty @!! go!"init")) (Val #()))
  {{ RET #(); ∃ (ch : Loc) (γe : SpscNames), ⌜ch ≠ chan.nil⌝ ∗
      d.[deferError, go!"errCh"] ↦ ch ∗
      isSpsc (V := GoInterface) γe ch (fun n v => iprop(⌜n = 0⌝ ∗ Q v)) (fun sent => iprop(⌜sent ≠ []⌝)) ∗
      spscProducer γe ([] : List GoInterface) ∗ spscConsumer γe ([] : List GoInterface) }} := by
  wp_start as Hch
  iapply wp_fupd
  wp_auto
  wp_apply (chan.wp_make2 (V := GoInterface) (W64 1)) as %ch %γc ⟨#Hisch, %Hcap, Hown⟩
  · ipureintro; decide
  ihave %Hnn := isChan_not_null (ch := ch) (γ := γc) (V := GoInterface) $$ Hisch
  imod start_spsc ch (fun n v => iprop(⌜n = 0⌝ ∗ Q v)) (fun sent => iprop(⌜sent ≠ []⌝)) γc $$ Hisch [Hown]
    with ⟨%γe, #Hspsc, Hprod, Hcons⟩
  · iright; iexact Hown
  imodintro
  iapply HΦ
  iexists ch, γe
  iframe
  iframe #
  ipureintro; exact Hnn

/-- `d.respond(err)` on the `*deferError` `d` (as `deferError.respond.spec`). -/
theorem _root_.Perennial.github_com.hashicorp.raft.deferError.respond.wp_proofQ (d : Loc) (Q : GoInterface → IProp GF) (err : GoInterface) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ∗
     ((deferResp d Q ∗ Q err) ∨
      deferDone d) }}
    (App (Val (d @!! go.GoType.PointerType deferError.ty @!! go!"respond")) (Val #err))
  {{ RET #(); deferDone d }} := by
  wp_start as Hpre
  unfold deferDone
  icases Hpre with (⟨Hresp, HQ⟩ | Hdone)
  · unfold deferResp
    icases Hresp with ⟨%ch, #Hch, (%Hnil | ⟨%γe, %Hne, #Hspsc, Hprod, Hr⟩)⟩
    · subst Hnil
      wp_auto
      iapply HΦ
      iexists _; iframe #; ileft; ipureintro; rfl
    · wp_auto
      rw [show decide (ch = chan.nil) = false from decide_eq_false Hne]
      wp_auto
      wp_apply (wp_spsc_send γe ch _ _ [] err) $$ [$Hspsc $Hprod HQ] as Hprod
      · iframe; ipureintro; rfl
      wp_apply (wp_spsc_close γe ch _ _ ([] ++ [err])) $$ [$Hspsc $Hprod]
      · ipureintro; simp
      iapply HΦ
      iexists ch; iframe #; iright; iframe
  · icases Hdone with ⟨%ch, #Hch, (%Hnil | Hr)⟩
    · subst Hnil
      wp_auto
      iapply HΦ
      iexists _; iframe #; ileft; ipureintro; rfl
    · wp_auto
      wp_if_destruct
      · iapply HΦ
        iexists _; iframe #; ileft; ipureintro; rfl
      · iapply HΦ
        iexists ch; iframe #; iright; iframe

/-- A non-blocking send on a bag channel (`select` with a `default`): the bag's predicate goes in
when the send happens (as `bag_send_au`). -/
theorem bag_nb_send_au {V : Type} [Pos.Countable V] [ZeroVal V] [TypedPointsto (GF := GF) V]
    {t : go.GoType} [IntoValTyped (GF := GF) V t]
    (γ : ChanNames) (ch : Loc) (P : V → IProp GF) (v : V) (Φ : IProp GF) :
    ⊢ £ 1 -∗ isChanBag γ ch P -∗ P v -∗ ▷ Φ -∗ nonblockingSendAuInner γ v Φ := by
  rw [isChanBag_unseal]; unfold isChanBagDef nonblockingSendAuInner
  iintro Hlc1 ⟨#Hch, #Hinv⟩ HP HΦ
  iapply ncfupd_of_fupd  -- (port) channel AUs are `|NC=…` now
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑nroot) $$ Hlc1 Hi with Hi
  unfold chanBagInv
  icases Hi with ⟨%s, Hoc0, Hi⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists s
  iframe Hoc0
  rcases s with buff | _ | _ | _ | _ | _ | _
  all_goals dsimp only
  case Buffered =>
    iintro Hoc
    imod Hmask with -
    imod Hclose $$ [Hoc Hi HP] with -
    · inext; iexists .Buffered (buff ++ [v])
      dsimp only
      iframe Hoc
      iapply BigSepL.bigSepL_append.2
      iframe Hi
      iapply BigSepL.bigSepL_singleton.2
      iexact HP
    imodintro
    iexact HΦ
  case RcvPending =>
    iintro Hoc
    imod Hmask with -
    imod Hclose $$ [Hoc HP] with -
    · inext; iexists .SndCommit v; iframe
    imodintro
    iexact HΦ
  all_goals first | itrivial | (iexfalso; iexact Hi)

end github_com.hashicorp.raft.futProof

end proof

end Perennial
