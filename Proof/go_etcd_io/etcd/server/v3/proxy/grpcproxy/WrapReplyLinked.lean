/- The proxy forwards a transaction response through protobuf. Retain the
outer ResponseOp's hidden fields and the non-null oneof wrapper at each step. -/
module

public import Proof.go_etcd_io.etcd.client.v3.PerTypeKVRest

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.Assumptions]

-- Each oneof member has a single pointer field. Store the inner reply
-- first, then its wrapper, and finally the enclosing ResponseOp.
set_option hygiene false in
local macro "freezeWrapper" wrapper:ident : tactic =>
  `(tactic| (
    iintro H
    unfold respWrap
    iapply (treeWp_ptr_fupd (V := etcdserverpb.ResponseOp))
    simp only [treeWp.eq_4, treeWpL.eq_2, treeWpL.eq_1]
    iapply (treeWp_ptr_fupd (V := $wrapper))
    simp only [treeWp.eq_4, treeWpL.eq_2, treeWpL.eq_1]
    iapply hin
    iintro %r Hr
    isplitr
    · ipureintro; exact isPanic_intoVal r
    simp [litBody, strctKes, kesσ, envσ]
    wp_auto
    iexists _
    isplitr
    · ipureintro; rfl
    iintro %w Hw
    ihave %hw := typedPointsto_not_null $$ Hw
    icases typedPointsto_split _ _ _ $$ Hw with Hw
    simp only [TypedPointsto.typedPointstoDef]
    icases Hw with ⟨HW, -⟩
    imod (typedPointsto_dfractional (GF := GF) _ r).dfractional_persist _ $$ HW with #HW
    imodintro
    repeat (isplitr; · ipureintro; first | trivial | exact isPanic_intoVal w)
    try simp [litBody, strctKes, kesσ, envσ]
    wp_auto
    iexists _
    isplitr
    · ipureintro; rfl
    iintro %p Hp
    ihave %hp := typedPointsto_not_null $$ Hp
    icases typedPointsto_split _ _ _ $$ Hp with Hp
    simp only [TypedPointsto.typedPointstoDef]
    icases Hp with ⟨Hst, HR, Hu, Hsc, -⟩
    imod pbMsg_alloc_nil etcdserverpb.ResponseOp p _ _ ⊤ $$ [Hst Hsc Hu] with #Hpb
    · iframe Hst Hsc Hu
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HR with #HR
    imodintro
    iapply H $$ %p %w %r %hp %hw Hpb HR HW Hr))

theorem treeWp_wrapResponseRangeFrozen (inner : VTree) (Q : Loc → IProp GF)
    (hin : ∀ Ψ : val → IProp GF, (∀ r : Loc, Q r -∗ Ψ #r) ⊢ treeWp inner Ψ) (Φ : val → IProp GF) :
    (∀ (p : Loc) (w : Loc) (r : Loc), ⌜p ≠ null⌝ -∗ ⌜w ≠ null⌝ -∗
      pbMsg etcdserverpb.ResponseOp p [] -∗
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseRange.ty) #w : GoInterface) -∗
      structFieldRef etcdserverpb.ResponseOp_ResponseRange go!"ResponseRange" w ↦□ r -∗ Q r -∗ Φ #p) ⊢
      treeWp (respWrap etcdserverpb.ResponseOp_ResponseRange.ty go!"ResponseRange" etcdserverpb.RangeResponse.ty inner) Φ := by
  freezeWrapper etcdserverpb.ResponseOp_ResponseRange

theorem treeWp_wrapResponsePutFrozen (inner : VTree) (Q : Loc → IProp GF)
    (hin : ∀ Ψ : val → IProp GF, (∀ r : Loc, Q r -∗ Ψ #r) ⊢ treeWp inner Ψ) (Φ : val → IProp GF) :
    (∀ (p : Loc) (w : Loc) (r : Loc), ⌜p ≠ null⌝ -∗ ⌜w ≠ null⌝ -∗
      pbMsg etcdserverpb.ResponseOp p [] -∗
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponsePut.ty) #w : GoInterface) -∗
      structFieldRef etcdserverpb.ResponseOp_ResponsePut go!"ResponsePut" w ↦□ r -∗ Q r -∗ Φ #p) ⊢
      treeWp (respWrap etcdserverpb.ResponseOp_ResponsePut.ty go!"ResponsePut" etcdserverpb.PutResponse.ty inner) Φ := by
  freezeWrapper etcdserverpb.ResponseOp_ResponsePut

theorem treeWp_wrapResponseDeleteRangeFrozen (inner : VTree) (Q : Loc → IProp GF)
    (hin : ∀ Ψ : val → IProp GF, (∀ r : Loc, Q r -∗ Ψ #r) ⊢ treeWp inner Ψ) (Φ : val → IProp GF) :
    (∀ (p : Loc) (w : Loc) (r : Loc), ⌜p ≠ null⌝ -∗ ⌜w ≠ null⌝ -∗
      pbMsg etcdserverpb.ResponseOp p [] -∗
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseDeleteRange.ty) #w : GoInterface) -∗
      structFieldRef etcdserverpb.ResponseOp_ResponseDeleteRange go!"ResponseDeleteRange" w ↦□ r -∗ Q r -∗ Φ #p) ⊢
      treeWp (respWrap etcdserverpb.ResponseOp_ResponseDeleteRange.ty go!"ResponseDeleteRange" etcdserverpb.DeleteRangeResponse.ty inner) Φ := by
  freezeWrapper etcdserverpb.ResponseOp_ResponseDeleteRange

theorem treeWp_wrapResponseTxnFrozen (inner : VTree) (Q : Loc → IProp GF)
    (hin : ∀ Ψ : val → IProp GF, (∀ r : Loc, Q r -∗ Ψ #r) ⊢ treeWp inner Ψ) (Φ : val → IProp GF) :
    (∀ (p : Loc) (w : Loc) (r : Loc), ⌜p ≠ null⌝ -∗ ⌜w ≠ null⌝ -∗
      pbMsg etcdserverpb.ResponseOp p [] -∗
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseTxn.ty) #w : GoInterface) -∗
      structFieldRef etcdserverpb.ResponseOp_ResponseTxn go!"ResponseTxn" w ↦□ r -∗ Q r -∗ Φ #p) ⊢
      treeWp (respWrap etcdserverpb.ResponseOp_ResponseTxn.ty go!"ResponseTxn" etcdserverpb.TxnResponse.ty inner) Φ := by
  freezeWrapper etcdserverpb.ResponseOp_ResponseTxn

end Perennial.EtcdGrove.grpcproxy
