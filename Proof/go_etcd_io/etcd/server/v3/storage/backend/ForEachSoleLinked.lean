/- A visitor may delete the sole entry of a batch bucket during restore.
Keep the bucket generations fixed across the callback. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvDeleteGen
public import Proof.go_etcd_io.bbolt.ForEachSoleLinked
public import Spec.go_etcd_io.bbolt.Tx__Bucket

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- Give the visitor the whole lock after the wrapper reads the transaction
field. Rebuild the lock at the same generations when bbolt returns. -/
private theorem batchLockedG_open (γ : BNames) (P : BParams) (b t : Loc) (st : BSess)
    (G : GoString → Nat) (c : Bool) :
    bF go!"batchTx" b ↦□ t ∗ batchLockedG (GF := GF) γ P b st G c ⊢
      txFOf t ↦ st.tx ∗ ownWTxG st.tx st.nm st.C st.S G ∗
      (txFOf t ↦ st.tx -∗ ownWTxG st.tx st.nm st.C st.S G -∗ batchLockedG γ P b st G c) := by
  unfold batchLockedG batchLockedWith writerG
  iintro ⟨#Ht, %t', %db, #Ht', Hown,
    ⟨%hk, Htx, Hpend, Hdel, HW, Hhkf, Hhk, Hdb, ⟨Hwtx, #Hwr⟩, Hrest⟩, Hg, Hwf⟩
  icombine Ht Ht' gives %Heq
  subst Heq
  iframe Htx Hwtx
  iintro Htx Hwtx
  iexists t, db
  iframe Ht Hown Hg Hwf
  iexists hk
  iframe
  iexact Hwr

variable [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

private theorem unsafeForEach.wp_proofSole
    (hBucket : bbolt.Tx.Bucket.spec (GF := GF) (hG := hG))
    (tx : Loc) (γ : DBNames) (C S : Data) (G : GoString → Nat)
    (bk : GoInterface) (bi : BucketInfo) (e : Ent) (fn : GoFunc) (I J : IProp GF)
    (he : bktEnts (bktOf S bi.name) = [e]) (hs : (bktEnts (bktOf C bi.name)).length ≤ 1) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        ownWTxG tx γ C S G ∗ isBucket bk bi ∗ I ∗
        □ ∀ (k v : GoSlice),
          {{ I ∗ ownWTxG tx γ C S G ∗ ⌜k ≠ slice.nil⌝ ∗ txBytes tx γ k e.1 ∗ txBytes tx γ v e.2 }}
            (App (App (Val #fn) (Val #k)) (Val #v))
          {{ RET #GoInterface.nil; ownWTxG tx γ C
              (S.insert bi.name ((bktOf S bi.name).delete e.1)) G ∗ J }} }}
      (App (App (App (Val (@! unsafeForEach)) (Val #tx)) (Val #bk)) (Val #fn))
    {{ RET #GoInterface.nil;
        ownWTxG tx γ C (S.insert bi.name ((bktOf S bi.name).delete e.1)) G ∗ J }} := by
  have hm : S.lookup bi.name = some (bktOf S bi.name) := by
    unfold bktOf at *
    cases h : S.lookup bi.name with
    | some m => rfl
    | none => simp [h, bktEnts, GMap.toList_empty] at he
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [ownWTxG, txLive, onFs_none hfs]
    iintro %Φ ⟨-, H, -⟩ HΦ
    iexfalso; iexact H
  simp only [ownWTxG, txLive, txBytes, onFs_some hfs]
  wp_start as ⟨Htx, #Hb, HI, #Hfn⟩
  iunfold isBucket at Hb
  icases Hb with ⟨%bo, %hbo, -, #Hname, -⟩
  subst hbo
  wp_auto
  wp_apply Hname as %ns #Hns
  have hB' := hBucket tx γ 1 (wView C S G) ns bi.name DFrac.discard false
  simp only [Bool.false_eq_true, ↓reduceIte] at hB'
  wp_apply hB' $$ [$Htx $Hns] as %b ⟨Htx, -, Hb⟩
  · ipureintro; exact fun _ => True.intro
  icases Hb with (%Hn | ⟨%Hn, #Hwb⟩)
  · exact absurd (hm.symm.trans Hn.1) (by simp)
  wp_if_destruct
  · exact absurd rfl Hn.2
  have hF' := bbolt.Bucket.ForEach.wp_proofSole (GF := GF) (hG := hG)
    tx γ (wView C S G) b bi.name (bktOf S bi.name) e fn I J rfl hm he hs
  simp only [wView.proj_gen, wView_setBkt] at hF'
  wp_apply hF'
    $$ [$Htx $Hwb $HI $Hfn] as ⟨Htx, HJ⟩
  iapply HΦ
  iframe
private theorem batchTx.UnsafeForEach.wp_proofSole
    (hBucket : bbolt.Tx.Bucket.spec (GF := GF) (hG := hG))
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (b t : Loc) (st : BSess) (c k : Bool) (bk : GoInterface) (bi : BucketInfo)
    (e : Ent) (fn : GoFunc) (I J : IProp GF)
    (he : bktEnts (bktOf st.S bi.name) = [e]) (hs : (bktEnts (bktOf st.C bi.name)).length ≤ 1) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗ batchLocked γ P b st c ∗
        isBucket bk bi ∗ I ∗
        □ ∀ (G : GoString → Nat) (key val : GoSlice),
          {{ I ∗ batchLockedG γ P b st G c ∗ ⌜key ≠ slice.nil⌝ ∗
              txBytes st.tx st.nm key e.1 ∗ txBytes st.tx st.nm val e.2 }}
            (App (App (Val #fn) (Val #key)) (Val #val))
          {{ RET #GoInterface.nil; batchLockedG γ P b (st.del bi e.1 k) G c ∗ J }} }}
      (App (App (Val (btOf t @!! go.GoType.PointerType batchTx.ty @!! go!"UnsafeForEach"))
        (Val #bk)) (Val #fn))
    {{ RET #GoInterface.nil; batchLocked γ P b (st.del bi e.1 k) c ∗ J }} := by
  wp_start as ⟨#Hb, #Ht, Hl, #Hbk, HI, #Hfn⟩
  ihave ⟨%G, Hl⟩ := batchLocked_gen γ P b st c $$ Hl
  ihave ⟨Htx, Hwtx, Hclose⟩ := batchLockedG_open γ P b t st G c $$ [$Ht $Hl]
  wp_auto
  let rest := fun s : BSess => iprop(txFOf t ↦ s.tx ∗
    (txFOf t ↦ s.tx -∗ ownWTxG s.tx s.nm s.C s.S G -∗ batchLockedG (GF := GF) γ P b s G c))
  wp_apply unsafeForEach.wp_proofSole hBucket st.tx st.nm st.C st.S G bk bi e fn
    iprop(I ∗ rest st) iprop(J ∗ rest (st.del bi e.1 k)) he hs
    $$ [$Hpkg $Hwtx $Hbk HI Htx Hclose] as ⟨Hwtx, HJ, Htx, Hclose⟩
  · isplitl [HI Htx Hclose]
    · unfold rest
      iframe
    iintro !> %key %val %Ψ !> ⟨⟨HI, Htx, Hclose⟩, Hwtx, %Hne, #Hkey, #Hval⟩ HΨ
    ihave Hl := Hclose $$ Htx Hwtx
    iapply Hfn $$ %G %key %val %Ψ [$HI $Hl $Hkey $Hval]
    · ipureintro; exact Hne
    inext
    iintro ⟨Hl, HJ⟩
    ihave ⟨Htx, Hwtx, Hclose⟩ := batchLockedG_open γ P b t (st.del bi e.1 k) G c $$ [$Ht $Hl]
    iapply HΨ
    iframe HJ
    unfold rest
    iframe Htx Hclose
    simp only [BSess.del]
    iexact Hwtx
  iapply HΦ
  iframe HJ
  iapply batchLockedG_forget γ P b (st.del bi e.1 k) G c
  simp only [BSess.del]
  iapply Hclose $$ Htx Hwtx

/-- The sole entry is deleted by the visitor. The callback gets the batch
lock at fixed bucket generations to run the ordinary key deletion. -/
theorem batchTxBuffered.UnsafeForEach.wp_proofSole
    (hBucket : bbolt.Tx.Bucket.spec (GF := GF) (hG := hG))
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (b t : Loc) (st : BSess) (c k : Bool) (bk : GoInterface) (bi : BucketInfo)
    (e : Ent) (fn : GoFunc) (I J : IProp GF)
    (he : bktEnts (bktOf st.S bi.name) = [e]) (hs : (bktEnts (bktOf st.C bi.name)).length ≤ 1) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗ batchLocked γ P b st c ∗
        isBucket bk bi ∗ I ∗
        □ ∀ (G : GoString → Nat) (key val : GoSlice),
          {{ I ∗ batchLockedG γ P b st G c ∗ ⌜key ≠ slice.nil⌝ ∗
              txBytes st.tx st.nm key e.1 ∗ txBytes st.tx st.nm val e.2 }}
            (App (App (Val #fn) (Val #key)) (Val #val))
          {{ RET #GoInterface.nil; batchLockedG γ P b (st.del bi e.1 k) G c ∗ J }} }}
      (App (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"UnsafeForEach"))
        (Val #bk)) (Val #fn))
    {{ RET #GoInterface.nil; batchLocked γ P b (st.del bi e.1 k) c ∗ J }} := by
  wp_start as ⟨#Hb, #Ht, Hl, #Hbk, HI, #Hfn⟩
  wp_apply batchTx.UnsafeForEach.wp_proofSole hBucket γ P W Pk Pr b t st c k bk bi e fn I J he hs
    $$ [$Hpkg $Hb $Ht $Hl $Hbk $HI $Hfn] as ⟨Hl, HJ⟩
  iapply HΦ
  iframe

end Perennial.EtcdGrove.backend
end
