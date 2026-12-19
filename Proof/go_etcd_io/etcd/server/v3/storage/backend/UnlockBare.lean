/-
**`batchTxBuffered.Unlock` in the client-facing mode** (`Unlock.spec_free`: no claimed bucket, A1.8 of
`auth-schema-srv`), and **without a part of the tracked buckets** (decision 3 of
`notes/backend-auth-split-plan.md`, Q3): the statement as it was before `Unlock` took a part to make
idle, for the callers that hand it none, and its derivation from the restated spec (the empty bucket
set).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__Unlock
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.TrackedLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.ClaimedLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend backend

section bare
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- A whole view and the original return wand are a direct publication. -/
theorem backend.publishView.direct (γ : BNames) (P : BParams) (st : BSess) (W Pk Q : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) :
    (∃ vd : VData, ⌜sbKept P st⌝ ∗ bView γ 1 vd ∗ Pk ∗ Pr (rbData P st.S) ∗
        (bView γ 1 (relog P vd st) -∗ W ∗ Q)) ⊢
      ∃ (vd : VData) (q : Qp), ⌜sbKept P st⌝ ∗ bView γ q vd ∗ Pk ∗ Pr (rbData P st.S) ∗
        publishView γ P st vd q W Q := by
  iintro ⟨%vd, %hk, Hv, Hp, Hr, Hk⟩
  iexists vd, (1 : Qp)
  iframe Hv Hp Hr
  isplitr
  · ipureintro; exact hk
  iunfold publishView
  ileft; iframe Hk; ipureintro; rfl

/-- A non-hook view change at the writeback step with a borrowed fraction. -/
theorem backend.batchTxBuffered.Unlock.barePubR
    (h : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (b t : Loc) (st : BSess) (Q : IProp GF) (vd : VData) (q : Qp) (E : CoPset)
    (Hhw : st.cnt.hw = false) (Hroom : sint.Z st.pend + P.hookMax < 2 ^ 58)
    (Hkept : sbKept P st) (Heq : vData P (st.C, writebackR st.W st.R) = sData P st.S) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b Pr ∗
        bF go!"batchTx" b ↦□ t ∗ batchLocked γ P b st ∗ wbTok γ ∗ Pk ∗ Pr (rbData P st.S) ∗
        bView γ q vd ∗ (bView γ q vd ={⊤, E}=∗ bView γ 1 vd ∗
          (bView γ 1 (relog P vd st) ={E, ⊤}=∗ W ∗ Q)) }}
      (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"Unlock")) (Val #()))
    {{ RET #(); Q }} := by
  iintro %Φ ⟨#Hpkg, #Hb, #Ht, Hl, Htok, HPk, HPr, Hv, Hpub⟩ HΦ
  icases batchLocked_cwOk γ P b st false $$ Hl with ⟨Hl, %Hcw⟩
  ihave Hl := batchLocked_claimed γ P b st $$ Hl
  ihave Hn : rbPart (GF := GF) γ (fun _ => False) (∅ : GMap GoString BktData) $$ []
  · iapply rbPart_none
  ihave Hrc := rbPartR_nil (hG := hG) γ (∅ : GMap GoString BktData)
  ihave #Hacc := rbAcc_nil (hG := hG) γ (unlockOk P st) iprop(True) ⊤
  ihave Hcf := rbConf_nil (hG := hG) γ (fun n => bktOf st.S n) iprop(True) ⊤
  iapply (h γ P W Pk Pr b t st Q (fun _ => False) ∅ [] ∅ iprop(True) iprop(True) ⊤
      CoPset.subseteq_top Hhw Hroom List.nodup_nil
      (fun n hn => by rw [Hcw rfl Hhw n] at hn; cases hn)) $$ %Φ [Hl Htok Hn Hrc Hcf HPk HPr Hv Hpub]
  · iframe Hl Htok Hn Hrc Hcf; iframe #
    iright
    iexists vd, q
    iframe Hv HPk HPr
    isplitr
    · ipureintro; exact Hkept
    iunfold publishView
    iright
    isplitr
    · ipureintro; exact Heq
    iexists E; iexact Hpub
  inext
  iintro ⟨HQ, -, -, -⟩
  iapply HΦ
  iexact HQ

/-- **`t.Unlock()` in the client-facing mode** (A1.8: `Unlock.spec` at no claimed bucket, `Sc = []`, `Rr = Rr' = True`;
the mode weakened by `batchLocked_claimed`, no claimed write recorded by `cwOk`), at the batch lock's view-indexed
client resource `Pr` (D11 (b), R-bk): what `Unlock.spec` said before A1.5, for the callers that claim nothing. -/
theorem backend.batchTxBuffered.Unlock.spec_freeR
    (h : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG)) :
    ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF) (b : Loc) (t : Loc)
      (st : BSess) (Q : IProp GF) (S : GoString → Prop) (r : GMap GoString BktData),
    st.cnt.hw = false → sint.Z st.pend + P.hookMax < 2 ^ 58 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b Pr ∗
        bF go!"batchTx" b ↦□ t ∗ batchLocked γ P b st ∗ wbTok γ ∗ rbPart γ S r ∗
        ((thinV γ (sData P st.S) (vData P (st.C, st.R)) ∗
           ⌜∀ n i, P.BT.lookup n = some i → P.HB n = false → bkOf st.W.bks i = []⌝ ∗ W ∗ Pk ∗ Pr (rbData P st.S) ∗ Q) ∨
         (∃ vd : VData, ⌜sbKept P st⌝ ∗ bView γ 1 vd ∗ Pk ∗ Pr (rbData P st.S) ∗ (bView γ 1 (relog P vd st) -∗ W ∗ Q))) }}
      (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"Unlock")) (Val #()))
    {{ RET #(); Q ∗ rbOwnIn γ S r }} := by
  intro γ P W Pk Pr b t st Q S r Hhw Hroom
  iintro %Φ ⟨#Hpkg, #Hb, #Ht, Hl, Htok, Hrb, Hcase⟩ HΦ
  icases batchLocked_cwOk γ P b st false $$ Hl with ⟨Hl, %Hcw⟩
  ihave Hl := batchLocked_claimed γ P b st $$ Hl
  ihave Hrc := rbPartR_nil (hG := hG) γ (∅ : GMap GoString BktData)
  ihave #Hacc := rbAcc_nil (hG := hG) γ (unlockOk P st) iprop(True) ⊤
  ihave Hcf := rbConf_nil (hG := hG) γ (fun n => bktOf st.S n) iprop(True) ⊤
  iapply (h γ P W Pk Pr b t st Q S r [] ∅ iprop(True) iprop(True) ⊤ CoPset.subseteq_top Hhw Hroom List.nodup_nil
    (fun n h => by rw [Hcw rfl Hhw n] at h; cases h)) $$ %Φ [Hl Htok Hrb Hrc Hcf Hcase]
  · iframe Hl Htok Hrb Hrc Hcf; iframe #
    icases Hcase with (H | H)
    · ileft; iexact H
    iright; iapply publishView.direct $$ H
  inext
  iintro ⟨HQ, Hin, -, -⟩
  iapply HΦ
  iframe HQ Hin

/-- **`t.Unlock()` in the client-facing mode** at the default client resource (`Pr := True`): `spec_freeR`'s
statement as it was before D11 (b). -/
theorem backend.batchTxBuffered.Unlock.spec_free
    (h : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG)) :
    ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (t : Loc) (st : BSess) (Q : IProp GF)
      (S : GoString → Prop) (r : GMap GoString BktData),
    st.cnt.hw = false → sint.Z st.pend + P.hookMax < 2 ^ 58 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b ∗
        bF go!"batchTx" b ↦□ t ∗ batchLocked γ P b st ∗ wbTok γ ∗ rbPart γ S r ∗
        ((thinV γ (sData P st.S) (vData P (st.C, st.R)) ∗
           ⌜∀ n i, P.BT.lookup n = some i → P.HB n = false → bkOf st.W.bks i = []⌝ ∗ W ∗ Pk ∗ Q) ∨
         (∃ vd : VData, ⌜sbKept P st⌝ ∗ bView γ 1 vd ∗ Pk ∗ (bView γ 1 (relog P vd st) -∗ W ∗ Q))) }}
      (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"Unlock")) (Val #()))
    {{ RET #(); Q ∗ rbOwnIn γ S r }} := by
  intro γ P W Pk b t st Q S r Hhw Hroom
  iintro %Φ ⟨#Hpkg, #Hb, #Ht, Hl, Htok, Hrb, Hcase⟩ HΦ
  iapply (backend.batchTxBuffered.Unlock.spec_freeR h γ P W Pk (fun _ => iprop(True)) b t st Q S r Hhw Hroom)
    $$ %Φ [Hl Htok Hrb Hcase] HΦ
  iframe Hl Htok Hrb; iframe #
  icases Hcase with (⟨Hth, Hp, HW, HPk, HQ⟩ | ⟨%vd, Hk, Hv, HPk, Hw⟩)
  · ileft
    iframe Hth Hp HW HPk HQ
  · iright
    iexists vd
    iframe Hk Hv HPk Hw

/-- `t.Unlock()` handed no part of the tracked buckets (`Unlock.spec_freeR` at the empty bucket set), at the batch
lock's view-indexed client resource `Pr`. -/
abbrev backend.batchTxBuffered.Unlock.specBareR : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF) (b : Loc) (t : Loc)
    (st : BSess) (Q : IProp GF),
  st.cnt.hw = false → sint.Z st.pend + P.hookMax < 2 ^ 58 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b Pr ∗
      bF go!"batchTx" b ↦□ t ∗ batchLocked γ P b st ∗ wbTok γ ∗
      ((thinV γ (sData P st.S) (vData P (st.C, st.R)) ∗
         ⌜∀ n i, P.BT.lookup n = some i → P.HB n = false → bkOf st.W.bks i = []⌝ ∗ W ∗ Pk ∗ Pr (rbData P st.S) ∗ Q) ∨
       (∃ vd : VData, ⌜sbKept P st⌝ ∗ bView γ 1 vd ∗ Pk ∗ Pr (rbData P st.S) ∗ (bView γ 1 (relog P vd st) -∗ W ∗ Q))) }}
    (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"Unlock")) (Val #()))
  {{ RET #(); Q }}

/-- **`Unlock` handed no part** (the empty bucket set), at `Pr`. -/
theorem backend.batchTxBuffered.Unlock.bareR
    (h : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG)) :
    backend.batchTxBuffered.Unlock.specBareR (GF := GF) (hG := hG) := by
  intro γ P W Pk Pr b t st Q h1 h2
  iintro %Φ ⟨#Hpkg, #Hb, #Ht, Hl, Hwb, Hbr⟩ HΦ
  ihave Hn : rbPart (GF := GF) γ (fun _ => False) (∅ : GMap GoString BktData) $$ []
  · iapply rbPart_none
  iapply (backend.batchTxBuffered.Unlock.spec_freeR h γ P W Pk Pr b t st Q (fun _ => False) ∅ h1 h2) $$ %Φ
    [Hl Hwb Hbr Hn]
  · iframe Hl Hwb Hbr Hn; iframe #
  inext
  iintro ⟨HQ, -⟩
  iapply HΦ
  iexact HQ

/-- `t.Unlock()` handed no part of the tracked buckets, at the default client resource (`specBareR` at `True`):
what its callers that need no idle part use. -/
abbrev backend.batchTxBuffered.Unlock.specBare : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (t : Loc) (st : BSess) (Q : IProp GF),
  st.cnt.hw = false → sint.Z st.pend + P.hookMax < 2 ^ 58 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b ∗
      bF go!"batchTx" b ↦□ t ∗ batchLocked γ P b st ∗ wbTok γ ∗
      ((thinV γ (sData P st.S) (vData P (st.C, st.R)) ∗
         ⌜∀ n i, P.BT.lookup n = some i → P.HB n = false → bkOf st.W.bks i = []⌝ ∗ W ∗ Pk ∗ Q) ∨
       (∃ vd : VData, ⌜sbKept P st⌝ ∗ bView γ 1 vd ∗ Pk ∗ (bView γ 1 (relog P vd st) -∗ W ∗ Q))) }}
    (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"Unlock")) (Val #()))
  {{ RET #(); Q }}

/-- **`Unlock` handed no part** (the empty bucket set). -/
theorem backend.batchTxBuffered.Unlock.bare
    (h : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG)) :
    backend.batchTxBuffered.Unlock.specBare (GF := GF) (hG := hG) := by
  intro γ P W Pk b t st Q h1 h2
  iintro %Φ ⟨#Hpkg, #Hb, #Ht, Hl, Hwb, Hbr⟩ HΦ
  ihave Hn : rbPart (GF := GF) γ (fun _ => False) (∅ : GMap GoString BktData) $$ []
  · iapply rbPart_none
  iapply (backend.batchTxBuffered.Unlock.spec_free h γ P W Pk b t st Q (fun _ => False) ∅ h1 h2) $$ %Φ [Hl Hwb Hbr Hn]
  · iframe Hl Hwb Hbr Hn; iframe #
  inext
  iintro ⟨HQ, -⟩
  iapply HΦ
  iexact HQ

end bare

end EtcdGrove
end Perennial
