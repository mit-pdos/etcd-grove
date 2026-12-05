/-
Proof of `Spec/go_etcd_io/etcd/client/v3/Op__toRequestOp.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.Op__toRequestOp
public import Spec.go_etcd_io.etcd.client.v3.Op__toRangeRequest
public import Spec.go_etcd_io.etcd.client.v3.Cmp__Clone
public import Spec.go_etcd_io.etcd.client.v3.Cmp__GetCompare
public import Proof.go_etcd_io.etcd.client.v3.OpTxnRequest

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem Op.toRequestOp.wp_proof (wp_toRangeRequest : Op.toRangeRequest.spec (GF := GF) (hG := hG))
    (wp_Clone : Cmp.Clone.spec (GF := GF) (hG := hG))
    (wp_GetCompare : Cmp.GetCompare.spec (GF := GF) (hG := hG)) :
    Op.toRequestOp.spec (GF := GF) (hG := hG) := by
  intro opv t
  obtain ⟨n, hn⟩ : ∃ n, sizeOf t = n := ⟨_, rfl⟩
  induction n using Nat.strongRecOn generalizing opv t with
  | ind n ih =>
  cases t with
  | leaf o =>
    wp_start as ⟨#HatT, %Hlv⟩
    iunfold opTAtC at HatT
    icases HatT with ⟨#Hat, -⟩
    obtain ⟨Ht, Hpv⟩ := Hlv o (by simp [OpT.leaves])
    simp only [OpT.wire]
    ihave #Hat' := Hat
    iunfold opFullAt at Hat'
    icases Hat' with ⟨Hat0, #Hkey, %Hf2, #Hval, -⟩
    iunfold opAt at Hat0
    icases Hat0 with ⟨%Hf, #Hend⟩
    unfold OpFields at Hf
    obtain ⟨ht, hko, -, -, hlease, hiv, hil, -⟩ := Hf2
    wp_auto
    rw [ht]
    rcases Ht with h1 | h2 | h3
    · rw [h1]
      wp_auto
      wp_method_call
      wp_call
      wp_auto
      iapply wp_fupd
      wp_apply wp_toRangeRequest opv o $$ [] as %r ⟨%req, Hr, #Hk, #He, %Hreq⟩
      · iframe #; ipureintro; exact h1
      obtain ⟨Hreq, Hruf⟩ := Hreq
      irename «$r0» => Hp
      irename «$v0» => Hw
      imod (reqOpFrozenAt_range (GF := GF) _ _ r _ _ req o.key o.base.rangeEnd _ _ ⊤) $$ [Hp Hw Hr] with #Hfz
      · isplitl [Hp]
        · iexact Hp
        isplitl [Hw]
        · iexact Hw
        isplitl [Hr]
        · iexact Hr
        isplitl []
        · iexact Hk
        isplitl []
        · iexact He
        ipureintro; exact ⟨rfl, rfl, Hruf, rfl⟩
      imodintro
      iapply HΦ
      have hlw : leafWire o = .get (rangeWireOf o) := by simp [leafWire, h1]
      rw [hlw, ← Hreq]
      iexact Hfz
    · rw [h2]
      iapply wp_fupd
      wp_auto
      rename_i rp
      irename «$r0» => Hp
      irename : (rp ↦ (_ : etcdserverpb.PutRequest)) => Hr
      irename «$v0» => Hw
      imod (reqOpFrozenAt_put (GF := GF) _ _ rp _ _ _ o.key o.val (putWireOf o) _ _ ⊤) $$ [Hp Hw Hr] with #Hfz
      · isplitl [Hp]
        · iexact Hp
        isplitl [Hw]
        · iexact Hw
        isplitl [Hr]
        · iexact Hr
        isplitl []
        · iexact Hkey
        isplitl []
        · iexact Hval
        ipureintro
        obtain ⟨-, hpk, -⟩ := Hf
        refine ⟨rfl, rfl, rfl, rfl, by simp only [putWireOf, hlease, hpk, hiv, hil], ?_⟩
        simpa [putWireOf, txn.putOpOf] using Hpv h2
      imodintro
      iapply HΦ
      have hlw : leafWire o = txn.putTxnOp (putWireOf o) := by
        simp [leafWire, h2, show (W64 2 = W64 1) = False by decide]
      rw [hlw]
      iexact Hfz
    · rw [h3]
      iapply wp_fupd
      wp_auto
      rename_i rp
      irename «$r0» => Hp
      irename : (rp ↦ (_ : etcdserverpb.DeleteRangeRequest)) => Hr
      irename «$v0» => Hw
      imod (reqOpFrozenAt_delete (GF := GF) _ _ rp _ _ _ o.key o.base.rangeEnd (deleteWireOf o) _ _ ⊤)
        $$ [Hp Hw Hr] with #Hfz
      · isplitl [Hp]
        · iexact Hp
        isplitl [Hw]
        · iexact Hw
        isplitl [Hr]
        · iexact Hr
        isplitl []
        · iexact Hkey
        isplitl []
        · iexact Hend
        ipureintro
        obtain ⟨-, hpk, -⟩ := Hf
        exact ⟨rfl, rfl, rfl, rfl, by simp only [deleteWireOf, hpk]⟩
      imodintro
      iapply HΦ
      have hlw : leafWire o = .delete (deleteWireOf o) := by
        simp [leafWire, h3, show (W64 3 = W64 1) = False by decide,
          show (W64 3 = W64 2) = False by decide]
      rw [hlw]
      iexact Hfz
  | txn o cs ts es =>
    wp_start as ⟨#Hat, HlvI⟩
    icases HlvI with %Hlv
    ihave #Hat' := Hat
    iunfold opTAtC at Hat'
    icases Hat' with ⟨#Hf, %Ht, -⟩
    iunfold opFullAt at Hf
    icases Hf with ⟨-, -, %Hf2, -, -⟩
    obtain ⟨ht, -⟩ := Hf2
    iapply wp_fupd
    wp_auto
    rw [ht, Ht]
    wp_auto
    have hrec : ∀ t ∈ ts ++ es, ∀ v, Op.toRequestOp.specAt (GF := GF) (hG := hG) v t := by
      intro t htm v
      have hsz : sizeOf t < n := by
        rw [← hn]
        rcases List.mem_append.mp htm with h | h
        · have := List.sizeOf_lt_of_mem h; simp only [OpT.txn.sizeOf_spec]; omega
        · have := List.sizeOf_lt_of_mem h; simp only [OpT.txn.sizeOf_spec]; omega
      exact ih (sizeOf t) hsz v t rfl
    wp_method_call
    wp_auto
    wp_apply (toTxnRequest_core wp_Clone wp_GetCompare opv o cs ts es hrec) $$ [] as %r ⟨%Hrn, #Hr⟩
    · iframe #; ipureintro; exact Hlv
    irename «$r0» => Hp
    irename «$v0» => Hw
    imod (reqOpFrozenAt_txn (GF := GF) _ _ r _ _ cs (OpT.wireL ts) (OpT.wireL es) ⊤) $$ [Hp Hw] with #Hfz
    · isplitl [Hp]
      · iexact Hp
      isplitl [Hw]
      · iexact Hw
      isplitl []
      · iexact Hr
      ipureintro; exact ⟨rfl, rfl, rfl⟩
    imodintro
    iapply HΦ
    simp only [OpT.wire]
    iexact Hfz

end proof

end EtcdGrove
end Perennial
