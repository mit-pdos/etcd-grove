/- Lean-first. I-N, I-R. The member bucket of a restart inside boot
is a prefix. The committed membership witness is retained separately. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerRestartCoreDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClusterImageRest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestLeased
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.DbCert

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-R. Resolve the server's bootstrap order using the committed boot log. -/
theorem srv_boot_order (γ : ServerRaftNames) (E : CoPset) (hE : ↑srvClusterN ⊆ E) :
    srvRaftLogInv (GF := GF) γ ⊢ |={E}=>
      ⌜γ.raft.cl.bootVoters = γ.raft.vs ∧ γ.raft.vs.Nodup ∧ γ.raft.vs.length < 2 ^ 16⌝ := by
  letI := srvStor (GF := GF) γ.raft
  iintro #Hinv
  iunfold srvRaftLogInv at Hinv
  icases Hinv with ⟨-, #Hcl, -, -, %Hpre, #Hboot, %Hvs⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨#Hc, -, -, -, -, -, -, -, %Hbl, -⟩
  iunfold srvRLogLb at Hboot
  icases Hboot with ⟨#Hlb, -⟩
  obtain ⟨-, Hnd, Hbo, Hsz⟩ := Hvs
  have Hids : BootIds γ.raft.vs (srvLE γ (γ.raft.boot.map EntryModel.ofM)) := by
    obtain ⟨hl, -, hk⟩ := Hbo
    refine ⟨by simp [srvLE, Hpre, hl], fun k e hb => ?_⟩
    simp only [srvLE, Hpre, List.nil_append, List.map_map, List.getElem?_map] at hb
    cases hk' : γ.raft.boot[k]? with
    | none => rw [hk'] at hb; simp at hb
    | some e0 =>
      rw [hk'] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      subst hb
      obtain ⟨-, -, -, m, hm, -, hp⟩ := hk k e0 hk'
      exact ⟨m, hm, hp⟩
  imod bootVoters_ids γ.raft.cl srvClusterN E γ.raft.vs _ hE Hids (by simp [srvLE, Hpre, Hbl])
    $$ Hc Hlb with %Hv
  imodintro; ipureintro
  exact ⟨Hv, Hnd, Hsz⟩

/-- I-N. During boot the list of peers supplied to restBoot is the whole
cluster, but only the entries already replayed wrote the members bucket.
At length zero its default empty value is enough. -/
theorem restModel_boot_confState (ps : List w64) (boot : List EntryM) (a : Nat)
    (hps : srvBootLogOk ps boot) (hnd : ps.Nodup) (hurl : bootURLsOk boot)
    (hbcc : ∀ e ∈ boot, ∀ cc, ccDecodeV1 e.Data' = some cc → ccAddOk (GMap.listToSet ps) cc)
    (D : backend.Data)
    (hD : memBktOf D = memBktOf (restModel (W64 0) boot ((boot.take a).map EntryModel.ofM)).bk) :
    ∀ cs, v3ConfStateIs D cs → confStateIs cs (Membership.simple (GMap.listToSet (ps.take a))) := by
  have hn := hnd.sublist (List.take_sublist a ps)
  have hids := bootSaved_ids _ _ (srvBootLogOk_take ps boot a hps)
  have h0 : bootInv ps [] (restBoot boot) := by
    refine ⟨memOk_memBoot ps boot hbcc, fun k v => ?_, ?_⟩
    · simp [memBktOf, restBoot, restBootBk, GMap.lookup_insert_eq_iff, bootSaved]
    · simp [restBoot, restBootBk, GMap.lookup_insert_eq_iff]
  have h1 := boot_fold ps [] (boot.take a) _ h0
    (fun e he => srvBootLog_all ps boot hps hbcc e (List.mem_of_mem_take he))
    (by simpa only [List.nil_append, hids] using hn)
    (by simpa only [List.nil_append] using bootURLsOk_take boot a hurl)
  simp only [List.nil_append] at h1
  obtain ⟨-, hb, -⟩ := h1
  simp only [restModel, List.foldl_map] at hD
  refine confState_of_memVoters _ hn _ ?_ ?_ D hD
  · intro k v hk
    obtain ⟨mm, hmm, rfl, rfl⟩ := (hb k v).1 hk
    refine ⟨mm, rfl, rfl, ?_, ?_⟩
    · rw [← hids]; exact List.mem_map.2 ⟨mm, hmm, rfl⟩
    · obtain ⟨e, he, hmm'⟩ := List.mem_filterMap.1 hmm
      obtain ⟨cc, hd, rfl⟩ := Option.map_eq_some_iff.1 hmm'
      exact (hbcc e (List.mem_of_mem_take he) cc hd).2.2.2
  · intro id hid
    rw [← hids] at hid
    obtain ⟨mm, hmm, rfl⟩ := List.mem_map.1 hid
    exact ⟨_, (hb _ _).2 ⟨mm, hmm, rfl, rfl⟩⟩

/-- I-N. Build the third confRowW case from the saved rest-model row.
The snapshot uses the prefix configuration and its own size bound.
The committed confAt remains a separate witness for confView. -/
theorem bootConfRows (γ : ServerRaftNames) (E : CoPset) (hE : ↑srvClusterN ⊆ E)
    (i : w64) (D : backend.Data) (M : Membership) (hi : uint.nat i < γ.raft.cl.bootLen)
    (h0 : W64 0 ∉ γ.raft.vs)
    (hD : memBktOf D = memBktOf (restModel (W64 0) γ.raft.boot
      ((γ.raft.boot.take (uint.nat i)).map EntryModel.ofM)).bk) :
    srvRaftLogInv (GF := GF) γ ∗ confAt γ.raft.cl (uint.nat i) M ⊢ |={E}=>
      confRowW γ.raft.cl i D M ∗
      confView γ.raft.cl (uint.nat i) (bootPfx γ.raft.cl (uint.nat i)) ∗
      ⌜∀ cs, v3ConfStateIs D cs → confStateIs cs (bootPfx γ.raft.cl (uint.nat i)) ∧
        storage.csIdCount cs ≤ storage.csIdMax⌝ := by
  iintro ⟨#HL, #HM⟩
  imod srv_boot_order γ E hE $$ HL with %h
  obtain ⟨hvs, hnd, hsz⟩ := h
  imod srv_confView_bootPfx γ (uint.nat i) M E hE hi h0 $$ [$HL $HM] with Hview
  iunfold srvRaftLogInv at HL
  icases HL with ⟨-, #Hcl, -, -, -, -, %Hvs⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨-, -, -, -, -, -, -, -, -, %Hurl, -, -, %Hbcc⟩
  have hc := restModel_boot_confState γ.raft.vs γ.raft.boot (uint.nat i) Hvs.2.2.1 hnd Hurl
    (fun e he cc hd => Hbcc e he cc hd) D hD
  have hs : GMap.size (GMap.listToSet (γ.raft.vs.take (uint.nat i))) ≤ 2 ^ 20 := by
    rw [GMap.size_list_to_set _ (hnd.sublist (List.take_sublist _ _)), List.length_take]
    omega
  imodintro
  iframe Hview
  isplit
  · iunfold confRowW
    iright; iright; ipureintro
    unfold bootPfx
    rw [hvs]
    exact ⟨hi, hc⟩
  ipureintro
  unfold bootPfx
  rw [hvs]
  exact fun cs hv => ⟨hc cs hv, csIdCount_simple_le cs _ (hc cs hv) hs⟩

open etcd_dist.Skel in
/-- I-N, I-B. Read the actual image, including a first-start backend
whose members bucket does not exist yet. Derive the prefix length from
the two log lower bounds. No configuration premise on the stored bytes. -/
theorem bootConfRows_of_image (γ : SrvRaft) (E : CoPset) (hE : ↑srvClusterN ⊆ E)
    (D : backend.Data) (M : Membership) (hi : uint.nat (metaIdx D) < γ.cl.bootLen)
    (h0 : W64 0 ∉ γ.vs) :
    srvRaftLogInv (GF := GF) ⟨γ, [], W64 0⟩ ∗ confAt γ.cl (uint.nat (metaIdx D)) M ∗
      (srvImageOn γ (metaIdx D) D ∨ ⌜bootWin D⌝) ⊢ |={E}=>
      confRowW γ.cl (metaIdx D) D M ∗
      confView γ.cl (uint.nat (metaIdx D)) (bootPfx γ.cl (uint.nat (metaIdx D))) ∗
      ⌜∀ cs, v3ConfStateIs D cs → confStateIs cs (bootPfx γ.cl (uint.nat (metaIdx D))) ∧
        storage.csIdCount cs ≤ storage.csIdMax⌝ := by
  iintro ⟨#HL, HM, HD⟩
  ihave %hb : ⌜memBktOf D = memBktOf (restModel (W64 0) γ.boot
      ((γ.boot.take (uint.nat (metaIdx D))).map EntryModel.ofM)).bk⌝ $$ [HD]
  · icases HD with (HD | %hw)
    · iunfold srvImageOn at HD
      icases HD with ⟨⟨%γk, %hk, Hdb⟩, -⟩
      iunfold dbImageOn at Hdb
      icases Hdb with ⟨%A, %u, #HA, %hf, -⟩
      ihave #HL' := HL
      iunfold srvRaftLogInv at HL'
      icases HL' with ⟨-, #Hcl, -, -, -, #HB, -⟩
      iunfold srvClusterOk at Hcl
      icases Hcl with ⟨-, -, -, -, -, -, -, -, %Hbl, -⟩
      ihave %hp := srvRLogLb_prefix ⟨γ, [], W64 0⟩ A (γ.boot.map EntryModel.ofM) $$ [HA HB]
      · iframe HA HB
      ipureintro
      obtain ⟨hlen, ⟨-, -, ⟨f, -, hr⟩, -⟩, -⟩ := hf
      have hnat : (uint.nat (metaIdx D) : Int) = uint.Z (metaIdx D) := by simp [uint.nat]
      change uint.Z (metaIdx D) = 0 + A.length at hlen
      change γ.cl.bootLen = γ.boot.length at Hbl
      change A <+: γ.boot.map EntryModel.ofM ∨ γ.boot.map EntryModel.ofM <+: A at hp
      have he : (γ.boot.take (uint.nat (metaIdx D))).map EntryModel.ofM = A := by
        rw [List.map_take]
        rcases hp with hR | hR
        · rw [show uint.nat (metaIdx D) = A.length by omega]
          exact (List.prefix_iff_eq_take.1 hR).symm
        · have := hR.length_le; rw [List.length_map] at this; omega
      unfold memBktOf
      rw [hr go!"members" (by decide) (by unfold auth.authBkts; decide),
        restLeasesWith_lookup_other _ _ _ _ (by decide), he, hk.1]
      rfl
    · ipureintro
      have hm := hw.2.2.2.2.1 go!"members" (by decide)
      rw [hw.1, show uint.nat (W64 0) = 0 from rfl]
      have he : bootRestView.lookup go!"members" = some ∅ := by
        simp [bootRestView, authBucketsAfter, restBootBk, GMap.lookup_insert_eq_iff]
      unfold bootBkOk at hm
      rw [he] at hm
      rcases hm with hm | hm | hm <;>
        simp [memBktOf, hm, restModel, restBoot, restBootBk, GMap.lookup_insert_eq_iff]
  iapply bootConfRows ⟨γ, [], W64 0⟩ E hE (metaIdx D) D M hi h0 hb
  iframe HL HM

#print axioms srv_boot_order
#print axioms restModel_boot_confState
#print axioms bootConfRows
#print axioms bootConfRows_of_image
end Perennial.EtcdGrove
