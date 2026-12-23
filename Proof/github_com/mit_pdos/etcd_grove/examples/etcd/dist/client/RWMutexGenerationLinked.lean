/- A linearizable reader-prefix check after a successful writer Lock.
Reader keys can be overwritten, so the check uses their modification revisions. -/
module

public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.RWMutexClearLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipes

open Iris Iris.BI Iris.ProofMode mvcc txn client

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- A reader returned after Lock must have been written strictly after the
pre-Lock read. Lock gives a non-strict floor, but the put at the writer's
creation revision can only have touched its own key. -/
theorem reader_mod_gt_floor (γ : KMNames) (hW : γ.W = recipeLog)
    (pfx wkey : GoString) (wid before c B R : w64) (s : List EtcdKv)
    (hfloor : sint.Z before ≤ sint.Z c) (hle : sint.Z B ≤ sint.Z R) :
    kmInv (GF := GF) γ ∗ keyCreatedAt (EM := etcdModelOfKV γ) pfx wkey [] wid c ∗
      rwHeldAt (EM := etcdModelOfKV γ) pfx .write wkey c B ∗
      □ kmEtcdState γ R (readerPrefix pfx) s ⊢
        |={⊤}=> ⌜∀ v ∈ s, sint.Z before < sint.Z v.modRev⌝ := by
  unfold keyCreatedAt
  rw [etcdModelOfKV_etcdState]
  iintro ⟨#Hinv, ⟨-, %t, #Ht, %Hcreated⟩, #Hheld, #Hs⟩
  ihave %Hmod := reader_mod_after_writer γ pfx wkey c B R s hle $$ [$Hheld $Hs]
  iunfold rwHeldAt at Hheld
  icases Hheld with ⟨%_, -, %Hwriter⟩
  ihave ⟨%M, #HM, %Htlog⟩ := kmEtcdState_elim γ c pfx t $$ Ht
  ihave ⟨%L, #HL, %Hslog⟩ := kmEtcdState_elim γ R (readerPrefix pfx) s $$ Hs
  ihave %Hcmp := kmLog_two γ M L $$ [$HM $HL]
  imod kmLog_W γ L $$ Hinv HL with %HW
  imodintro
  ipureintro
  obtain ⟨U, hM, hL, -, hlen, -⟩ := Hcmp
  obtain ⟨cs, hcs, hp⟩ := HW
  rw [hW] at hcs
  have hrec : recipeLog L := by
    intro ds hd
    rcases List.mem_cons.mp (hp.subset hd) with rfl | hm
    · left; simp
    exact hcs _ hm
  obtain ⟨hc, hcm, rfl⟩ := Htlog
  obtain ⟨hr, hrl, rfl⟩ := Hslog
  obtain ⟨w, hw, hwk, -, hwm, -⟩ := Hcreated.2.2
  have hcB := Hwriter.2.2.1
  have hw' := (mem_underPfx.mp hw).1
  rw [← stateAt_of_prefix hM (r := _) (by omega),
      stateAt_of_prefix hL (r := _) (by omega)] at hw'
  have hlenL := Nat.lt_of_le_of_lt hL.length_le hlen
  obtain ⟨ds, x, l, hds, hx⟩ := mod_put L hlenL _ (by omega) w hw'
  intro v hv
  have hvmod := Hmod v hv
  by_cases he : v.modRev = c
  · obtain ⟨hv', hk⟩ := mem_underPfx.mp hv
    obtain ⟨es, y, j, hes, hy⟩ := mod_put L hlenL _ (by omega) v hv'
    rw [he, ← hwm, hds] at hes
    cases hes
    obtain ⟨_, hkey⟩ := recipeLog_onePut (fun _ => True) L hrec ds (List.mem_of_getElem? hds)
    exact absurd ((hkey _ y j hy trivial).trans ((hkey _ x l hx trivial).symm.trans hwk))
      (rwKeys_ne hk Hwriter.1)
  word

/-- Keep the actual slice and its heap representation for the caller's loop. -/
theorem reader_mod_gt_floor_of_prefix (γ : KMNames) (hW : γ.W = recipeLog)
    (pfx wkey : GoString) (wid before c B : w64) (resp : Loc)
    (hfloor : sint.Z before ≤ sint.Z c) :
    kmInv (GF := GF) γ ∗ keyCreatedAt (EM := etcdModelOfKV γ) pfx wkey [] wid c ∗
      rwHeldAt (EM := etcdModelOfKV γ) pfx .write wkey c B ∗
      prefixRead (EM := etcdModelOfKV γ) (readerPrefix pfx) B resp ⊢
        |={⊤}=> ∃ (sl : GoSlice) (m : KvMap) (s : List EtcdKv),
          structFieldRef go_etcd_io.etcd.client.v3.GetResponse go!"Kvs" resp ↦□ sl ∗
          sl ↦*□ (m.map Prod.snd) ∗ kvValsAt m s ∗
          ⌜sint.Z sl.len = s.length ∧ ∀ v ∈ s, sint.Z before < sint.Z v.modRev⌝ := by
  unfold prefixRead
  rw [etcdModelOfKV_etcdState]
  iintro ⟨#Hinv, #Hcr, #Hheld, %R, %s, %sl, %m, -, -, #Hs, #Hsl, #Hps, #Hvals, %Hread⟩
  imod reader_mod_gt_floor γ hW pfx wkey wid before c B R s hfloor Hread.1
    $$ [$Hinv $Hcr $Hheld $Hs] with %Hmod
  imodintro
  iexists sl, m, s
  iframe Hsl Hps Hvals
  ipureintro; exact ⟨Hread.2, Hmod⟩

end Perennial.EtcdGrove.recipes
end
