/- A successful writer acquisition excludes any earlier reader version.
The proof uses the writer's actual hold revision and the modification
revision of the key returned by a later linearizable prefix Get. -/
module
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.InvRWMutex
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.RecipeHistory

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipes

open Iris Iris.BI Iris.ProofMode mvcc txn client Perennial.EtcdGrove.concurrency

/-- NewRWMutex has already appended the slash to pfx. -/
def readerPrefix (pfx : GoString) : GoString := (pfx ++ RWRole.name .read) ++ go!"/"

theorem readerPrefix_under (pfx : GoString) : pfx <+: readerPrefix pfx :=
  (List.prefix_append _ _).trans (List.prefix_append _ _)

theorem rwKeys_ne {pfx rkey wkey : GoString}
    (hr : readerPrefix pfx <+: rkey)
    (hw : (pfx ++ RWRole.name .write) ++ go!"/" <+: wkey) : rkey ≠ wkey := by
  obtain ⟨rs, rfl⟩ := hr
  obtain ⟨ws, rfl⟩ := hw
  simp only [readerPrefix, List.append_assoc, ne_eq, List.append_cancel_left_eq]
  intro h
  have he : (go!"read" ++ go!"/" ++ rs : GoString).head? =
      (go!"write" ++ go!"/" ++ ws : GoString).head? := by
    simp only [List.append_assoc]; exact congrArg List.head? h
  change some (W8 114) = some (W8 119) at he
  revert he; decide

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- Pass the reader's observed revision as the floor for Lock. The reader and
writer cannot be created at one revision, even if their sessions coincide. -/
theorem reader_before_writer (γ : KMNames) (hW : γ.W = recipeLog)
    (pfx rkey wkey : GoString) (rid wid h c A B : w64) (hle : sint.Z A ≤ sint.Z c) :
    kmInv (GF := GF) γ ∗
      keyCreatedAt (EM := etcdModelOfKV γ) pfx rkey [] rid h ∗
      rwHeldAt (EM := etcdModelOfKV γ) pfx .read rkey h A ∗
      keyCreatedAt (EM := etcdModelOfKV γ) pfx wkey [] wid c ∗
      rwHeldAt (EM := etcdModelOfKV γ) pfx .write wkey c B ⊢
        |={⊤}=> ⌜0 < sint.Z h ∧ sint.Z h < sint.Z c⌝ := by
  unfold keyCreatedAt rwHeldAt
  rw [etcdModelOfKV_etcdState]
  iintro ⟨#Hinv, ⟨-, %s, #Hs, %Hr⟩, ⟨%_, -, %Hra⟩, ⟨-, %t, #Ht, %Hw⟩, ⟨%_, -, %Hwb⟩⟩
  by_cases he : h = c
  · subst c
    ihave %Hst := kmEtcdState_agree γ h pfx s t $$ [$Hs $Ht]
    subst t
    ihave ⟨%L, #HL, %Hlog⟩ := kmEtcdState_elim γ h pfx s $$ Hs
    imod kmLog_W γ L $$ Hinv HL with %HW
    ihave %Hlen : ⌜L.length < 2 ^ 63⌝ $$ []
    · iunfold kmLog at HL
      icases HL with ⟨%_, -, %hL⟩
      ipureintro; exact hL.2.2.1
    exfalso
    obtain ⟨cs, hcs, hp⟩ := HW
    rw [hW] at hcs
    have hrec : recipeLog L := by
      intro ds hd
      rcases List.mem_cons.mp (hp.subset hd) with rfl | hm
      · left; simp
      exact hcs _ hm
    obtain ⟨hpos, hlt, rfl⟩ := Hlog
    obtain ⟨v, hv, hk, hc, -⟩ := Hr.2.2
    obtain ⟨w, hw, hwk, hwc, -⟩ := Hw.2.2
    have hm := onePutLog_same_key (fun _ => True) L Hlen (recipeLog_onePut _ L hrec)
      _ _ (by omega) (by omega) v w (mem_underPfx.mp hv).1 (mem_underPfx.mp hw).1
      trivial trivial (hc.trans hwc.symm)
    exact rwKeys_ne Hra.1 Hwb.1 (hk.symm.trans (hm.trans hwk))
  imodintro
  ipureintro
  have := Hra.2.2.1
  exact ⟨Hr.1, by word⟩

/-- A later prefix read cannot contain an unchanged record from before the
writer's creation. A lease expiry, a revoke or a delete all permit this proof. -/
theorem reader_mod_after_writer (γ : KMNames) (pfx wkey : GoString) (c B R : w64)
    (s : List EtcdKv) (hle : sint.Z B ≤ sint.Z R) :
    rwHeldAt (GF := GF) (EM := etcdModelOfKV γ) pfx .write wkey c B ∗
      kmEtcdState γ R (readerPrefix pfx) s ⊢
        ⌜∀ v ∈ s, sint.Z c ≤ sint.Z v.modRev⌝ := by
  unfold rwHeldAt
  rw [etcdModelOfKV_etcdState]
  iintro ⟨⟨%t, #Ht, %Hheld⟩, Hs⟩
  ihave ⟨%L, #HL, %Hlog⟩ := kmEtcdState_elim γ R (readerPrefix pfx) s $$ Hs
  let u := underPfx pfx (stateAt L (sint.Z R).toNat)
  ihave Hu : kmEtcdState (GF := GF) γ R pfx u $$ []
  · unfold kmEtcdState
    iexists L
    iframe HL
    ipureintro; exact ⟨Hlog.1, Hlog.2.1, rfl⟩
  ihave %Hp := kmEtcdState_modrev_persist γ R B pfx u t $$ [$Hu $Ht]
  ipureintro
  intro v hv
  rw [Hlog.2.2] at hv
  obtain ⟨hmem, hk⟩ := mem_underPfx.mp hv
  have hpk := (readerPrefix_under pfx).trans hk
  have hmu : v ∈ u := mem_underPfx.mpr ⟨hmem, hpk⟩
  by_cases hm : sint.Z v.modRev ≤ sint.Z B
  · exact Hheld.2.2.2 v (Hp v hmu hm hle) hpk
  have := Hheld.2.2.1
  omega

end Perennial.EtcdGrove.recipes
end
