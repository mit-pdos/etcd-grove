/-
The common ghost step of a replica from idle over `CSys` (the part `EpaxosStar/`'s own; as `Epaxos/`'s
`GhostStep.lean`, without the pending broadcast): a handler's protocol step taken at its start
(`CSys.handle`): replica `i`'s state, its outboxes (empty before: the replica was idle) and its channel
move with the authority; the outboxes are handed out with the re-proposal tokens of the outputs
(`outsOkB`). The streams' relation is kept (`netOk_handle`: the sends enter `core.net` and the outbox
together). Then `startRecoveryForInstance` (`CStep.recover`, `ep_recoverB`), with `alive` all true (the
lead's decision (c′), plan §12.11: a recovery's skipped peers are dropped by `ep_sendLost`).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.GhostSend
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Mono

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net github_com.imdea_software.swiftpaxos_epaxos.kvs
open model

attribute [local instance] GooseGlobalGS.gooseInvGS

/-! ## The streams across a handler step -/

theorem handle_outbox (S : CSys) (core' : Sys WCmd) (i : Nat) (outs : List (Out WCmd)) (fr to : Nat) :
    (S.handle core' i outs).outbox fr to =
      S.outbox fr to ++ (if fr = i then outs.filterMap (Out.sendTo to) else []) := by
  by_cases h : fr = i
  · subst h; simp [CSys.handle]
  · simp [CSys.handle, h]

/-- The streams' relation is kept by a handler step whose sends enter the core's streams. -/
theorem netOk_handle {S : CSys} {core' : Sys WCmd} {i : Nat} {outs : List (Out WCmd)}
    (hnet : ∀ fr to, core'.net fr to =
      S.core.net fr to ++ (if fr = i then outs.filterMap (Out.sendTo to) else []))
    (fr to : Nat) (ws : List wmsg.Msg) (tags : List (Option Nat)) (dl : List Nat) :
    netOk (S.handle core' i outs) fr to ws tags dl ↔ netOk S fr to ws tags dl := by
  unfold netOk
  have hc : (S.handle core' i outs).core = core' := rfl
  rw [handle_outbox, hc, hnet]
  constructor
  · rintro ⟨mid, h1, h2⟩
    refine ⟨mid, ?_, h2⟩
    rw [← List.append_assoc] at h1
    exact List.append_cancel_right h1
  · rintro ⟨mid, h1, h2⟩
    exact ⟨mid, by rw [h1, List.append_assoc], h2⟩

theorem netOk_handle_apply (S : CSys) (i : Nat) (σ' : RS) (outs : List (Out WCmd))
    (fr to : Nat) (ws : List wmsg.Msg) (tags : List (Option Nat)) (dl : List Nat) :
    netOk (S.handle (S.core.apply i σ' outs) i outs) fr to ws tags dl ↔ netOk S fr to ws tags dl :=
  netOk_handle (fun fr to => by rw [Sys.apply_net]) fr to ws tags dl

theorem netOk_congr {S S' : CSys} (hn : S'.core.net = S.core.net) (ho : S'.outbox = S.outbox)
    (fr to : Nat) (ws : List wmsg.Msg) (tags : List (Option Nat)) (dl : List Nat) :
    netOk S' fr to ws tags dl ↔ netOk S fr to ws tags dl := by
  unfold netOk; rw [hn, ho]

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]
variable [EpCfg]

theorem netInvB_congr_iff (γ : EpNames) {S S' : CSys}
    (h : ∀ fr to ws tags dl, netOk S' fr to ws tags dl ↔ netOk S fr to ws tags dl) :
    netInvB (GF := GF) γ S' = netInvB γ S := by
  unfold netInvB netCellB netEntryB; simp only [h]

/-- The outboxes of an idle replica move to `new` (each authority half was `[]`). -/
theorem outboxes_update (γ : EpNames) (i : Nat) (cur new : Nat → List (model.Msg WCmd)) :
    ([∗list] to ∈ List.range nR, ghostVar (γ.proto.outbox i to) (1 : Qp).half (cur to)) -∗
    ([∗list] to ∈ List.range nR, outboxFragB (GF := GF) γ i to []) ==∗
      ⌜∀ to < nR, cur to = []⌝ ∗
      ([∗list] to ∈ List.range nR, ghostVar (γ.proto.outbox i to) (1 : Qp).half (new to)) ∗
      ([∗list] to ∈ List.range nR, outboxFragB γ i to (new to)) := by
  iintro Ha Hf
  ihave H := (BigSepL.bigSepL_sep_eqv
    (Φ := fun _ to => ghostVar (GF := GF) (γ.proto.outbox i to) (1 : Qp).half (cur to))
    (Ψ := fun _ to => outboxFragB γ i to [])).2 $$ [Ha Hf]
  · isplitl [Ha]
    · iexact Ha
    · iexact Hf
  imod bigSepL_bupd_mono (List.range nR)
    (fun to => iprop(ghostVar (γ.proto.outbox i to) (1 : Qp).half (cur to) ∗ outboxFragB γ i to []))
    (fun to => iprop(⌜cur to = []⌝ ∗ ghostVar (γ.proto.outbox i to) (1 : Qp).half (new to) ∗
      outboxFragB γ i to (new to))) (fun to _ => by
        unfold outboxFragB
        iintro ⟨H1, %h, H2⟩
        ihave %e := gvar_agree _ _ _ $$ H1 H2
        imod gvar_update _ _ _ (new to) $$ H1 H2 with ⟨H1, H2⟩
        imodintro
        iframe
        ipureintro; exact ⟨e, h⟩) $$ H with H
  ihave ⟨Hp, H⟩ := BigSepL.bigSepL_sep_eqv.1 $$ H
  ihave %hp := (BigSepL.bigSepL_pure (φ := fun _ to => cur to = []) (l := List.range nR)).1 $$ Hp
  ihave ⟨Ha, Hf⟩ := BigSepL.bigSepL_sep_eqv.1 $$ H
  imodintro
  iframe
  ipureintro
  intro to hto
  exact hp to to (range_getElem? hto)

/-- The re-proposal tokens of the outputs as the outputs' resources. -/
theorem toks_outOk (γ : EpNames) (i : Nat) (hi : i < nR) :
    ∀ outs : List (Out WCmd),
      ([∗list] p ∈ outs.filterMap Out.repOf, chanTok (GF := GF) γ i p) ⊢ [∗list] o ∈ outs, outOkB γ i o
  | [] => by iintro -; iapply BigSepL.bigSepL_nil.2; iempintro
  | o :: os => by
    cases o with
    | send to m =>
      simp only [List.filterMap_cons, Out.repOf]
      iintro H
      iapply BigSepL.bigSepL_cons.2
      isplitr; · unfold outOkB; ipureintro; trivial
      iapply toks_outOk γ i hi os $$ H
    | ev e =>
      simp only [List.filterMap_cons, Out.repOf]
      iintro H
      iapply BigSepL.bigSepL_cons.2
      isplitr; · unfold outOkB; ipureintro; trivial
      iapply toks_outOk γ i hi os $$ H
    | repropose p =>
      simp only [List.filterMap_cons, Out.repOf]
      iintro H
      ihave ⟨Hp, H⟩ := BigSepL.bigSepL_cons.1 $$ H
      iapply BigSepL.bigSepL_cons.2
      isplitl [Hp]
      · unfold outOkB inChanB
        isplitr; · ipureintro; exact hi
        iexact Hp
      iapply toks_outOk γ i hi os $$ H

/-- **The ghost step of a handler from idle** (the authority's part): the replica's state becomes
`σ'` (`crtInstance` does not decrease), its outboxes the outputs' sends, its channel grows by the
outputs' re-proposals, whose tokens are minted; the system becomes `S.handle (S.core.apply i σ' outs)`. -/
theorem ghost_handleB (γ : EpNames) (S : CSys) (i : Nat) (σ σ' : RS) (outs : List (Out WCmd))
    (hi : i < nR) (hcrt : ∀ q, σ.crtInstance q ≤ σ'.crtInstance q) :
    sysAuthB (GF := GF) γ S -∗ repFragB γ i σ -∗ repIdleB γ i ==∗
      ⌜S.core.rs i = σ ∧ S.execCur i = [] ∧ S.execIdx i = 0 ∧ ∀ to < nR, S.outbox i to = []⌝ ∗
      sysAuthB γ (S.handle (S.core.apply i σ' outs) i outs) ∗ repFragB γ i σ' ∗ outsOkB γ i outs := by
  iintro Ha Hf Hidle
  ihave ⟨Hi, Hclose⟩ := sysAuthB_acc γ S i hi $$ Ha
  ihave %hσ := rep_agree γ S i σ $$ Hi Hf
  iunfold sysAuthRepB at Hi
  iunfold repFragB at Hf
  iunfold repIdleB at Hidle
  icases Hi with ⟨⟨%L, HL, %hL⟩, Hob, Hcu, Hch, Hex⟩
  icases Hf with ⟨-, %L', HL', %hL'⟩
  ihave %hLL := rsAuth_agree _ _ _ _ _ $$ HL HL'
  obtain ⟨-, rfl⟩ := hLL
  icases Hidle with ⟨Hobf, Hcuf⟩
  imod rep_update γ i L σ σ' hi hL'.2 hcrt $$ HL HL' with ⟨HL, Hf⟩
  imod outboxes_update γ i (S.outbox i) (fun to => outs.filterMap (Out.sendTo to)) $$ Hob Hobf
    with ⟨%hob, Hob, Hobf⟩
  iunfold curFragB at Hcuf
  icases Hcuf with ⟨-, Hcuf⟩
  ihave %hcu := gvar_agree _ _ _ $$ Hcu Hcuf
  imod chan_mint γ i (outs.filterMap Out.repOf) (S.proposeChan i) $$ Hch with ⟨Hch, Htoks⟩
  ihave Htoks := toks_outOk γ i hi outs $$ Htoks
  imodintro
  isplitr
  · ipureintro
    exact ⟨hσ, (Prod.mk.inj hcu).1, (Prod.mk.inj hcu).2, hob⟩
  let S' := S.handle (S.core.apply i σ' outs) i outs
  isplitl [Hclose HL Hob Hcu Hch Hex]
  · iapply Hclose $$ %S' %(fun j hj => ⟨by simp [S', CSys.handle, upd_other _ _ _ _ hj],
      by simp [S', CSys.handle, upd_other _ _ _ _ hj], rfl, rfl,
      by simp [S', CSys.handle, upd_other _ _ _ _ hj], rfl, rfl⟩)
    iunfold sysAuthRepB
    isplitl [HL]
    · rw [show S'.core.rs i = σ' by simp [S', CSys.handle]]; iexact HL
    isplitl [Hob]
    · iapply BigSepL.bigSepL_mono ?_ $$ Hob
      intro k to hk
      obtain ⟨rfl, hk'⟩ := range_getElem?_eq hk
      rw [show S'.outbox i to = outs.filterMap (Out.sendTo to) by
        simp [S', CSys.handle, hob to hk']]
    rw [show S'.execCur i = S.execCur i from rfl, show S'.execIdx i = S.execIdx i from rfl,
      show S'.execLog i = S.execLog i from rfl, show eutOf S' i = eutOf S i from rfl,
      show S'.proposeChan i = S.proposeChan i ++ outs.filterMap Out.repOf by simp [S', CSys.handle]]
    iframe
  iframe Hf
  iunfold outsOkB
  iframe Hobf Htoks
  iunfold curFragB
  isplitr; · ipureintro; exact hi
  iexact Hcuf

/-- **A handler's ghost step from idle** (the invariant's part): the code-level step `hstep` (whose
result is `S.handle (S.core.apply i σ' outs)`) of the invariant's system. -/
theorem ep_handleB (γ : EpNames) (N : Namespace) (E : CoPset) (i : Nat) (σ σ' : RS)
    (outs : List (Out WCmd)) (hE : ↑N ⊆ E) (hi : i < nR)
    (hcrt : ∀ q, σ.crtInstance q ≤ σ'.crtInstance q)
    (hstep : ∀ S : CSys, CReachable S → S.core.rs i = σ → S.idle i →
      CStep S (S.handle (S.core.apply i σ' outs) i outs)) :
    ⊢ inv N (epInvB (GF := GF) γ) -∗ repFragB γ i σ -∗ repIdleB γ i -∗ £ 1 ={E}=∗
      repFragB γ i σ' ∗ outsOkB γ i outs := by
  iintro #Hinv Hf Hidle Hlc
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := E \ ↑N) $$ Hlc Hi with Hi
  iunfold epInvB at Hi
  icases Hi with ⟨%S, Ha, %hR, Hkv, Hfired, Hn, Hops⟩
  imod ghost_handleB γ S i σ σ' outs hi hcrt $$ Ha Hf Hidle with ⟨%hpre, Ha, Hf, Ho⟩
  let S' := S.handle (S.core.apply i σ' outs) i outs
  have hR' : CReachable S' := creachable_step hR (hstep S hR hpre.1 hpre.2.1)
  imod Hclose $$ [Ha Hkv Hfired Hn Hops] with -
  · inext
    iunfold epInvB
    iexists S'
    iframe Ha
    isplitr; · ipureintro; exact hR'
    rw [show S'.kv = S.kv from rfl, show S'.fired = S.fired from rfl, show S'.ops = S.ops from rfl,
      netInvB_congr_iff γ (netOk_handle_apply S i σ' outs)]
    iframe
  imodintro
  iframe

/-- **`startRecoveryForInstance(x)`** on a request carrying `crtLb γ i x.q n`, `x.i ≤ n`
(`CStep.recover`, every peer alive: (c′)). -/
theorem ep_recoverB (γ : EpNames) (N : Namespace) (E : CoPset) (i : Nat) (σ : RS) (x : InstId)
    (n : Int) (hE : ↑N ⊆ E) (hi : i < nR) (hq : x.q < nR) (hn : (x.i : Int) ≤ n) :
    ⊢ inv N (epInvB (GF := GF) γ) -∗ repFragB γ i σ -∗ repIdleB γ i -∗ crtLbB γ i x.q n -∗ £ 1 ={E}=∗
      repFragB γ i (hRecover σ (fun _ => true) x).1 ∗ outsOkB γ i (hRecover σ (fun _ => true) x).2 := by
  iintro #Hinv Hf Hidle #Hlb Hlc
  ihave %hv := crtLb_validB γ i x.q σ n $$ Hf Hlb
  iapply ep_handleB γ N E i σ _ _ hE hi
    (Mono.hRecover (Mono.refl σ) (fun _ => true) x).crt
    (fun S _ hσ hidle => by
      subst hσ
      exact CStep.recover S i (fun _ => true) x hi hidle hq (Int.le_trans hn hv)) $$ Hinv Hf Hidle Hlc

end ghost

end Perennial.github_com.imdea_software.swiftpaxos_epaxos
