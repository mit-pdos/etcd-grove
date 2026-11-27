/-
Proof of `Spec/newStore.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.cache.v3.newStore
public import Spec.k8s_io.utils.third_party.forked.golang.btree.New
public import Spec.go_etcd_io.etcd.cache.v3.kvItemLess
public import Spec.go_etcd_io.etcd.cache.v3.newRingBuffer

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.cache.v3 k8s_io.utils.third_party.forked.golang

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.cache.v3.Assumptions]

-- `wp_load` from a persistent struct points-to: the field-store `AccessStrict` instances
-- (which need `DFrac.own 1`) are found first and the search does not backtrack.
attribute [-instance] snapshot.snapshot_access_store_rev snapshot.snapshot_access_store_tree

theorem newStore.wp_proof
    (wp_btree_New : btree.New.spec (GF := GF) (hG := hG))
    (wp_kvItemLess : kvItemLess.spec (GF := GF) (hG := hG))
    (wp_newRingBuffer : newRingBuffer.spec (GF := GF) (hG := hG)) :
    newStore.spec (GF := GF) (hG := hG) := by
  have wp_btree_New : btree.New.modelSpec (GF := GF) (hG := hG) := btree.New.modelSpec_of wp_btree_New
  intro E R G degree cap
  wp_start as ⟨%Hdeg, %Hcap, #HR0⟩
  ihave #HR0' : □ R StoreState.init.latestRev $$ []
  · rw [show StoreState.init.latestRev = W64 0 from rfl]; iexact HR0
  wp_auto
  ihave #Hless : btLessSpec (functions kvItemLess []) (kvItemIs (hG := hG)) kvLess $$ []
  · unfold btLessSpec
    iintro %a %b %va %vb
    imodintro
    iintro %Φ' Hpre HΦ'
    iapply wp_kvItemLess a b va vb $$ [Hpre] HΦ'
    iframe
    iPkgInit
  ihave #HlessP := btLessProbeSpec_ofItem (functions kvItemLess []) (kvItemIs (hG := hG)) kvLess
    $$ Hless
  wp_apply wp_btree_New kvItemPtrT degree (functions kvItemLess []) (kvItemIs (hG := hG)) kvLess
    $$ [Hless] as %t Ht
  · iframe # ∗; ipureintro; exact ⟨Hdeg, kvLess_swo⟩
  wp_apply wp_newRingBuffer (snapshot.ty.PointerType) cap _ (snapCert (hG := hG) E) Prod.fst $$ []
    as %r Hr
  · isplitr
    · ipureintro; exact Hcap
    unfold revisionOfSpec
    iintro %p %h
    imodintro
    iintro %Φ' #Hp HΦ'
    unfold snapCert snapIs
    icases Hp with ⟨⟨%t', #Hpt, -⟩, -⟩
    wp_auto
    iapply HΦ'
    itrivial
  iNamed Hr
  wp_auto
  iStructNamed «$r0»
  iStructNamedPrefix latest "L"
  ipersist degree
  have Hok' : RingOk rb (sint.nat cap) ([] : List (w64 × KvMap)).length := Hok
  ihave Hhist := ownRingBuffer_intro (storeHistAddr «$r0_ptr») (sint.nat cap) (snapCert (hG := hG) E)
    Prod.fst [] rb ents Hok' Hrev Hsorted $$ history Hbuf Hitems HrevOf
  iclear Hr
  imod ghostVar_alloc (GF := GF) StoreState.init with ⟨%γs, Hgs⟩
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%γr, Hauth, #Hlb⟩
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%γsn, Hsauth, -⟩
  imod ghostVar_alloc (GF := GF) (some ([] : KvMap)) with ⟨%γt, Hgt⟩
  icases ghostVar_split γt (some ([] : KvMap)) (1 : Qp).half (1 : Qp).half $$ [Hgt] with ⟨Hgt1, Hgt2⟩
  · rw [Qp.half_add_half]; iexact Hgt
  have Hinv0 : StoreInv (sint.nat cap) StoreState.init := by
    constructor <;> simp [StoreState.init, RevSorted] <;> first | word | skip
  let γ : StoreNames := ⟨γs, γr, γsn, γt⟩
  imod sync.init_RWMutex (storeLockInv (hG := hG) «$r0_ptr» γ (sint.nat cap) E R G)
    (storeMuAddr «$r0_ptr») $$ [Hgs Hauth Lrev Hhist Hgt1 Hsauth] mu with Htoks
  · inext
    unfold storeLockInv storeLockRest
    iexists StoreState.init
    simp only [named, γ]
    iframe
    iframe HR0'
    isplitr
    · ipureintro; intro h hh; simp [StoreState.init] at hh
    isplitr
    · unfold gapList; imodintro; iintro %g %hg; simp [StoreState.init, gapsOf] at hg
    ipureintro; exact Hinv0
  imod inv_alloc storeTreeN ⊤ (storeTreeInv (hG := hG) «$r0_ptr» γ) $$ [Hgt2 Ltree Ht] with #HtreeInv
  · inext
    unfold storeTreeInv storeLatestTree
    iexists some []
    simp only [γ]
    iframe Hgt2
    iexists t
    iframe
    unfold kvsAt
    imodintro
    iintro %e %He
    exact absurd He List.not_mem_nil
  iapply wp_fupd
  wp_apply sync.RWMutex.wp_RLocker
  wp_apply sync.wp_NewCond as %c #Hcond
  ipersist revCond
  obtain ⟨n, hn⟩ : ∃ n, sync.rwmutex.actualMaxReaders.toNat = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by have := sync.actualMaxReaders_pos; omega)).symm⟩
  rw [hn, List.replicate_succ, Nat.add_sub_cancel]
  icases BigSepL.bigSepL_cons.1 $$ Htoks with ⟨Hw, Hrd⟩
  icases sync.ownRWMutex_guard $$ Hw with ⟨-, #Hguard⟩
  imodintro
  iapply HΦ $$ %«$r0_ptr» %γ
  isplitr
  · unfold isStore
    iexists c, degree
    simp only [named]
    iframe #
    ipureintro
    refine ⟨Hdeg, ?_, ?_⟩ <;> word
  isplitr
  · unfold isStoreWriter; iexact Hguard
  isplitr
  · unfold storeRevLb
    rw [show sint.nat (W64 0) = 0 from rfl]
    iexact Hlb
  unfold storeReader
  iexact Hrd

end proof

end EtcdGrove
end Perennial
