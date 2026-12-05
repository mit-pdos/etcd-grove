/-
**The members' peer URLs at a committed log** (B6′, 2026-12-04: the P5 lemmas moved here from
`NewServerRFacts.lean`, where the snapshot path, which `NewServerRFacts` imports, could not use them):
the rest model's members at a committed log are the boot members overwritten by attribute writes, so
their ids and peer URLs are the boot log's (`committed_peerURLs`), and agree between two committed logs
(`committed_peerURLs_eq`: `RaftCluster.Recover.spec`'s B6′ at `applySnapshot`); the local member among
them and their number bounded (`restModel_local_size`: `Recover.specFolded`'s owned case, B9). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestReplay

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-! ### P5: the members' peer URLs at a committed log -/

/-- The boot fold leaves a key no saved boot member has. -/
theorem memBootFold_notin (l : List EntryM) (acc : GMap w64 apply.MemberM) (k : w64)
    (hk : k ∉ (bootSaved l).map (·.id)) :
    (l.foldl (fun mem e => match ccDecodeV1 e.Data' with
        | some cc => mem.insert cc.nodeId (membership.ccMemberAt cc)
        | none => mem) acc).lookup k = acc.lookup k := by
  induction l generalizing acc with
  | nil => rfl
  | cons e l ih =>
    rw [List.foldl_cons]
    cases hd : ccDecodeV1 e.Data' with
    | none =>
      have hk' : k ∉ (bootSaved l).map (·.id) := by simpa [bootSaved, hd] using hk
      exact ih _ hk'
    | some cc =>
      have hk' : k ∉ (bootSaved l).map (·.id) ∧ cc.nodeId ≠ k := by
        simp only [bootSaved, List.filterMap_cons, hd, Option.map_some, List.map_cons,
          List.mem_cons, not_or] at hk
        exact ⟨hk.2, fun h => hk.1 (by rw [← h]; rfl)⟩
      simp only
      rw [ih _ hk'.1, GMap.lookup_insert_ne _ _ hk'.2]

/-- **A boot entry's member is the boot members' at its node**, the saved ids distinct. -/
theorem memBoot_lookup (boot : List EntryM) (hnd : ((bootSaved boot).map (·.id)).Nodup)
    (e : EntryM) (he : e ∈ boot) (cc : ConfChangeM) (hd : ccDecodeV1 e.Data' = some cc) :
    (memBoot boot).lookup cc.nodeId = some (membership.ccMemberAt cc) := by
  unfold memBoot
  generalize (∅ : GMap w64 apply.MemberM) = acc
  induction boot generalizing acc with
  | nil => cases he
  | cons e' l ih =>
    rw [List.foldl_cons]
    have hsplit := bootSaved_append [e'] l
    simp only [List.singleton_append] at hsplit
    have hnd' : ((bootSaved l).map (·.id)).Nodup := by
      rw [hsplit, List.map_append] at hnd; exact (List.nodup_append.1 hnd).2.1
    by_cases hl : e ∈ l
    · exact ih hnd' hl _
    · have he' : e = e' := by
        rcases List.mem_cons.1 he with h | h
        · exact h
        · exact absurd h hl
      subst he'
      have hsv : bootSaved (e :: l) = membership.ccMemberAt cc :: bootSaved l := by
        simp [bootSaved, hd]
      rw [hsv, List.map_cons, List.nodup_cons] at hnd
      refine (memBootFold_notin l _ cc.nodeId (by exact hnd.1)).trans ?_
      simp only [hd]
      rw [GMap.lookup_insert]

/-- **The boot entries keep the boot members**: each boot `AddNode` puts back the member the boot
members already hold at its node. -/
theorem bootFold_mem (boot : List EntryM) (hnd : ((bootSaved boot).map (·.id)).Nodup)
    (Q : List EntryM)
    (hQ : ∀ e ∈ Q, e ∈ boot ∧ e.Type' = W32 1 ∧ ∀ cc, ccDecodeV1 e.Data' = some cc → cc.type = W32 0)
    (r : apply.RestM) (h : ∀ f, r.mem.lookup f = (memBoot boot).lookup f) :
    ∀ f, (Q.foldl (fun r e => restEntry (W64 0) (EntryModel.ofM e) r) r).mem.lookup f =
      (memBoot boot).lookup f := by
  induction Q generalizing r with
  | nil => exact h
  | cons e Q ih =>
    rw [List.foldl_cons]
    apply ih (fun e' he' => hQ e' (List.mem_cons_of_mem _ he')) _
    obtain ⟨heb, hty, hcc⟩ := hQ e List.mem_cons_self
    have htyne : (EntryModel.ofM e).typ ≠ W32 0 := by
      simp only [EntryModel.ofM, hty]; decide
    unfold restEntry
    rw [if_neg htyne]
    simp only [EntryModel.ofM]
    cases hd : ccDecodeV1 e.Data' with
    | none => exact h
    | some cc =>
      simp only
      unfold ccRest
      split
      · split
        · rw [apply.RestM.putIn_mem]
          intro f
          simp only [GMap.lookup_insert_eq_iff]
          split
          · next he => rw [← he, memBoot_lookup boot hnd e heb cc hd]
          · exact h f
        · next hne => exact absurd (hcc cc hd) hne
      · exact h

/-- Attribute writes keep every member's peer URLs. -/
theorem foldMem_peerURLs (S : List EntryModel) (mem : GMap w64 apply.MemberM) (f : w64) :
    ((foldMem S mem).lookup f).map apply.MemberM.peerURLs =
      (mem.lookup f).map apply.MemberM.peerURLs := by
  induction S generalizing mem with
  | nil => rfl
  | cons m S ih =>
    show ((foldMem S (memStep m mem)).lookup f).map _ = _
    rw [ih]
    unfold memStep
    cases attrOf m with
    | none => rfl
    | some a =>
      simp only
      unfold memUpd
      cases hl : mem.lookup a.memberID with
      | none => simp only
      | some mm =>
        simp only
        by_cases hf : a.memberID = f
        · subst hf; rw [GMap.lookup_insert, hl]; rfl
        · rw [GMap.lookup_insert_ne _ _ hf]

/-- (Probe P5; the restart contract's clause (G); B6′, 2026-12-04: moved here from `NewServerRFacts`,
without the KV invariant it did not use) **The members' peer URLs at a committed log are the
boot log's**: no committed conf change adds a member (every `AddNode` names a present id) and the
attribute updates keep peer URLs (`withAttrs`). Past the bootstrap log, `RestReplay`'s phase-2
invariant (`memSync_boot`, `fold_sync`) makes the members the boot members overwritten by attribute
writes (`foldMem`), which keep peer URLs (`foldMem_peerURLs`); the boot entries put back the members
`memBoot` already holds (`bootFold_mem`, `memBoot_lookup`: the saved ids distinct). -/
theorem committed_peerURLs (γ : ServerRaftNames) (A : List EntryModel)
    (hpre : γ.pre = []) :
    ⊢ srvRaftLogInv (GF := GF) γ -∗ srvRLogLb γ A ={⊤}=∗
      ⌜∀ f, ((restModel (W64 0) γ.raft.boot A).mem.lookup f).map apply.MemberM.peerURLs =
        ((memBoot γ.raft.boot).lookup f).map apply.MemberM.peerURLs⌝ := by
  iintro #Hinv #HA
  ihave #Hinv' := Hinv
  iunfold srvRaftLogInv at Hinv'
  icases Hinv' with ⟨-, #Hcl, -, -, -, #Hb, %Hvs0⟩
  have hvs : _ ∧ _ := ⟨Hvs0.2.1, Hvs0.2.2.1⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨-, -, -, -, -, -, -, -, -, %Hurl, -, -, %Hbcc0⟩
  ihave %Hpfx := srvRLogLb_prefix γ _ A $$ [Hb HA]
  · iframe Hb HA
  ihave #HA' := HA
  iunfold srvRLogLb at HA'
  icases HA' with ⟨#Hl, %Hidx⟩
  imod srv_committed_ccBoot γ (srvLE γ A) ⊤ (fun _ _ => CoPset.mem_full) $$ [Hinv Hl] with %Hcc
  · iframe Hinv Hl
  imodintro
  ipureintro
  intro f
  have hps := hvs.2
  have hnd : ((bootSaved γ.raft.boot).map (·.id)).Nodup := by
    rw [bootSaved_ids _ _ hps]; exact hvs.1
  have hbt : ∀ e ∈ γ.raft.boot, e ∈ γ.raft.boot ∧ e.Type' = W32 1 ∧
      ∀ cc, ccDecodeV1 e.Data' = some cc → cc.type = W32 0 := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    obtain ⟨-, -, hkk⟩ := hps
    obtain ⟨-, -, hty, m, hd, hmt, -⟩ := hkk k _ (List.getElem?_eq_getElem hk)
    exact ⟨he, hty, fun cc hd' => by rw [hd] at hd'; cases hd'; exact hmt⟩
  rcases Hpfx with hR | hR
  · -- past the bootstrap log: the boot members, overwritten by attribute writes
    obtain ⟨R, hR⟩ := hR
    have hcfg : γ.raft.cfg = GMap.listToSet γ.raft.vs := rfl
    have hmem : ∀ m ∈ A, m.typ = W32 1 → ccWideOk γ.raft.cfg m.data := fun m hm ht =>
      Hcc m.toLE (by simp only [srvLE, hpre, List.nil_append]; exact List.mem_map_of_mem hm) ht
    have hbcc : ∀ e ∈ γ.raft.boot, ∀ cc, ccDecodeV1 e.Data' = some cc →
        ccAddOk (GMap.listToSet γ.raft.vs) cc :=
      -- (route B) the boot policy's, `srvClusterOk`'s boot fact
      fun e he cc hd => Hbcc0 e he cc hd
    have hcc : ∀ e ∈ R, e.typ ≠ W32 0 → ∀ cc, ccDecodeV1 e.data = some cc →
        ccApplyOk (GMap.listToSet γ.raft.vs) cc := by
      intro e he hne cc hd
      have hin : e ∈ A := by rw [← hR]; exact List.mem_append_right _ he
      obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hin
      obtain ⟨-, hty⟩ := Hidx k e (by rw [← hke]; exact List.getElem?_eq_getElem hk)
      rcases hty with h0 | ⟨h1, -⟩
      · exact absurd h0 hne
      · exact hmem e hin h1 cc hd
    have hsync := memSync_boot γ.raft.vs γ.raft.boot hps hvs.1 Hurl hbcc
    have hfold : restModel (W64 0) γ.raft.boot A =
        R.foldl (fun r m => restEntry (W64 0) m r)
          (γ.raft.boot.foldl (fun r e => restEntry (W64 0) (EntryModel.ofM e) r)
            (restBoot γ.raft.boot)) := by
      rw [← hR]; simp [restModel, List.foldl_append, List.foldl_map]
    rw [hfold, fold_sync γ.raft.vs (W64 0) R _ hsync
      (memVoters_boot γ.raft.vs γ.raft.boot hps hvs.1 Hurl hbcc) hcc, foldMem_peerURLs,
      bootFold_mem γ.raft.boot hnd γ.raft.boot hbt (restBoot γ.raft.boot) (fun _ => rfl)]
  · -- within the bootstrap log
    have hA : A = (γ.raft.boot.take A.length).map EntryModel.ofM := by
      rw [List.map_take]; exact (List.prefix_iff_eq_take.1 hR)
    have hfold : restModel (W64 0) γ.raft.boot A =
        (γ.raft.boot.take A.length).foldl (fun r e => restEntry (W64 0) (EntryModel.ofM e) r)
          (restBoot γ.raft.boot) := by
      have h1 : restModel (W64 0) γ.raft.boot A = restModel (W64 0) γ.raft.boot
          ((γ.raft.boot.take A.length).map EntryModel.ofM) := congrArg _ hA
      rw [h1]; unfold restModel; rw [List.foldl_map]
    rw [hfold, bootFold_mem γ.raft.boot hnd _ (fun e he => hbt e (List.mem_of_mem_take he))
      (restBoot γ.raft.boot) (fun _ => rfl)]

/-- The boot fold keeps the keys it has and adds the saved boot members' ids. -/
theorem memBootFold_isSome (l : List EntryM) (acc : GMap w64 apply.MemberM) (k : w64)
    (hk : k ∈ (bootSaved l).map (·.id)) :
    ((l.foldl (fun mem e => match ccDecodeV1 e.Data' with
        | some cc => mem.insert cc.nodeId (membership.ccMemberAt cc)
        | none => mem) acc).lookup k).isSome = true := by
  induction l generalizing acc with
  | nil => simp [bootSaved] at hk
  | cons e l ih =>
    rw [List.foldl_cons]
    by_cases hl : k ∈ (bootSaved l).map (·.id)
    · exact ih _ hl
    · cases hd : ccDecodeV1 e.Data' with
      | none =>
        exfalso; apply hl; simpa [bootSaved, hd] using hk
      | some cc =>
        have hkc : cc.nodeId = k := by
          simp only [bootSaved, List.filterMap_cons, hd, Option.map_some, List.map_cons,
            List.mem_cons] at hk
          rcases hk with h | h
          · exact h.symm
          · exact absurd h hl
        simp only
        rw [memBootFold_notin l _ k hl, hkc, GMap.lookup_insert]
        rfl

/-- (B9, 2026-12-04) **The local member among the restart image's members, a handful of them**: at a
committed log whose members' peer URLs are the boot log's (`committed_peerURLs`, `bootClusterImageR`'s
premise), a boot id `id` is among the members, and they are at most `2^62` (the boot ids, fewer than
`2^61`). What `Recover.specFolded`'s owned case takes (`bootstrappedCluster.Finalize.spec`'s restart
arm). -/
theorem restModel_local_size (ps : List w64) (boot : List EntryM) (L : List EntryModel) (id : w64)
    (hst : ∀ f, ((restModel (W64 0) boot L).mem.lookup f).map apply.MemberM.peerURLs =
      ((memBoot boot).lookup f).map apply.MemberM.peerURLs)
    (hps : srvBootLogOk ps boot) (hid : id ∈ ps) :
    ((restModel (W64 0) boot L).mem !! id).isSome ∧
      GMap.size (restModel (W64 0) boot L).mem ≤ 2 ^ 62 := by
  have hids := bootSaved_ids ps boot hps
  have hkey : ∀ k, ((restModel (W64 0) boot L).mem.lookup k).isSome =
      ((memBoot boot).lookup k).isSome := by
    intro k
    have := congrArg Option.isSome (hst k)
    simpa only [Option.isSome_map] using this
  -- the boot members' keys are the boot ids
  have hin : ∀ k, ((memBoot boot).lookup k).isSome = true → k ∈ ps := by
    intro k hk
    apply Classical.byContradiction
    intro hn
    rw [← hids] at hn
    have h0 : (memBoot boot).lookup k = (∅ : GMap w64 apply.MemberM).lookup k :=
      memBootFold_notin boot ∅ k hn
    rw [h0] at hk
    simp at hk
  refine ⟨?_, ?_⟩
  · show ((restModel (W64 0) boot L).mem.lookup id).isSome = true
    rw [hkey]
    exact memBootFold_isSome boot ∅ id (by rw [hids]; exact hid)
  · have hle : GMap.size (restModel (W64 0) boot L).mem ≤ ps.length := by
      rw [GMap.size_eq_dom_list_length]
      exact List.Nodup.length_le_of_subset (GMap.nodup_dom_list _)
        (fun k hk => hin k (by rw [← hkey]; exact (GMap.mem_dom_list _ k).1 hk))
    obtain ⟨hlen, hlt, -⟩ := hps
    have : (ps.length : Int) < 2 ^ 61 := by rw [← hlen]; exact hlt
    omega

/-- (B6′, 2026-12-04) **The members' peer URLs agree between two committed logs** (`committed_peerURLs` at
each): what `RaftCluster.Recover.spec`'s premise B6′ needs at the snapshot path, between the applied log
and the image's. -/
theorem committed_peerURLs_eq (γ : ServerRaftNames) (A A' : List EntryModel) (hpre : γ.pre = []) :
    ⊢ srvRaftLogInv (GF := GF) γ -∗ srvRLogLb γ A -∗ srvRLogLb γ A' ={⊤}=∗
      ⌜∀ f, ((restModel (W64 0) γ.raft.boot A').mem !! f).map apply.MemberM.peerURLs =
        ((restModel (W64 0) γ.raft.boot A).mem !! f).map apply.MemberM.peerURLs⌝ := by
  iintro #Hinv #HA #HA'
  imod committed_peerURLs γ A hpre $$ Hinv HA with %h
  imod committed_peerURLs γ A' hpre $$ Hinv HA' with %h'
  imodintro
  ipureintro
  intro f
  exact (h' f).trans (h f).symm


/-- (#84 (ii), 2026-12-05) **The members at a committed log are voters**: the boot log's conf changes are
the boot policy's (`ccAddOk`: voters) and the committed log's the committed log's policy (`ccApplyOk`:
voter `AddNode`s or promotions), so the rest model's members are voters (`memVoters_restModel`'s
`memOk`). What the cluster's lock invariant (`rcLockInv`'s `allVoters`) needs of a recovered image
(`RaftCluster.Recover.spec`'s premise at `applySnapshot`, `Finalize`'s restart). -/
theorem committed_voters (γ : ServerRaftNames) (A : List EntryModel) (hpre : γ.pre = []) :
    ⊢ srvRaftLogInv (GF := GF) γ -∗ srvRLogLb γ A ={⊤}=∗
      ⌜membership.allVoters (restModel (W64 0) γ.raft.boot A).mem⌝ := by
  iintro #Hinv #HA
  ihave #Hinv' := Hinv
  iunfold srvRaftLogInv at Hinv'
  icases Hinv' with ⟨-, #Hcl, -, -, -, -, -⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨-, -, -, -, -, -, -, -, -, -, -, -, %Hbcc0⟩
  ihave #HA' := HA
  iunfold srvRLogLb at HA'
  icases HA' with ⟨#Hl, %Hidx⟩
  imod srv_committed_ccBoot γ (srvLE γ A) ⊤ (fun _ _ => CoPset.mem_full) $$ [Hinv Hl] with %Hcc
  · iframe Hinv Hl
  imodintro
  ipureintro
  have hmem : ∀ m ∈ A, m.typ = W32 1 → ccWideOk γ.raft.cfg m.data := fun m hm ht =>
    Hcc m.toLE (by simp only [srvLE, hpre, List.nil_append]; exact List.mem_map_of_mem hm) ht
  have hcc : ∀ e ∈ A, e.typ ≠ W32 0 → ∀ cc, ccDecodeV1 e.data = some cc →
      ccApplyOk (GMap.listToSet γ.raft.vs) cc := by
    intro e hin hne cc hd
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hin
    obtain ⟨-, hty⟩ := Hidx k e (by rw [← hke]; exact List.getElem?_eq_getElem hk)
    rcases hty with h0 | ⟨h1, -⟩
    · exact absurd h0 hne
    · exact hmem e hin h1 cc hd
  have hbcc : ∀ e ∈ γ.raft.boot, ∀ cc, ccDecodeV1 e.Data' = some cc →
      ccAddOk (GMap.listToSet γ.raft.vs) cc := fun e he cc hd => Hbcc0 e he cc hd
  have h := (memVoters_restModel γ.raft.vs (W64 0) γ.raft.boot A hbcc hcc).1
  intro k mm hk
  exact (h k mm hk).2.2

end lemmas

end EtcdGrove
end Perennial
