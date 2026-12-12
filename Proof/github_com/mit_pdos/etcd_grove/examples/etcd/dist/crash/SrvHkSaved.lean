/- Lean-first. The live hook joins its I-L rest certificate with the actual
post-hook rows at the saved prefix. The startup bounds refer to one fixed
owner stage. No right to instantiate the stage later is exported. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.SrvHk
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.DbCert
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.BootOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ILAgree
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyRDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVApplyOn

@[expose] public section
set_option linter.unusedSectionVars false

noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
  go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-L. Both ways of obtaining the existing hook certificate give the
same rest image at any committed prefix of the saved length, including
a commit reached through the startup bound. -/
theorem srvHk_rest_saved (γr : ReadNames) (k0 n0 : Nat) (P : backend.BParams)
    (S : backend.Data) (A : List EntryModel)
    (hp : ∀ b ∈ mvcc.restBuckets, P.RB b = true)
    (hz : γr.raft.ai0 = W64 0) (hi : uint.nat (metaIdx S) = A.length) :
    srvHk (GF := GF) γr k0 n0 P S ∗ srvRLogLb γr.raft A ⊢ ⌜restImg γr k0 A S⌝ := by
  have he : (A.length : Int) = uint.Z (bkImage.metaIdxOf S) := by
    rw [← hi]
    change (uint.nat (metaIdx S) : Int) = uint.Z (metaIdx S)
    simp [uint.nat]
  have hv : ∀ b ∈ mvcc.restBuckets, S.lookup b = (backend.rbData P S).lookup b := by
    intro b hb
    rw [backend.rbData_lookup, hp b hb, ite_eq_left rfl]
  unfold srvHk ilCert
  iintro ⟨H, #HA⟩
  icases H with (H | H)
  · icases H with ⟨%B, #HB, %h⟩
    obtain ⟨hl, hr⟩ := h
    rw [hz] at hl
    rw [show uint.Z (W64 0) = 0 from rfl] at hl
    ihave %heq := srvRLogLb_eq_of_len γr A B (by omega) $$ [$HA $HB]
    ipureintro
    exact heq.symm ▸ restImg_congr hv hr
  · icases H with ⟨%B, #HB, %h⟩
    obtain ⟨hl, hm, hr⟩ := h
    change uint.nat (metaIdx S) = n0 at hm
    ihave %heq := srvRLogLb_eq_of_len γr A B (by omega) $$ [$HA $HB]
    ipureintro
    exact heq.symm ▸ restImg_congr hv hr

/-- I-L, I-B. Rows that the rest filter cannot supply. At the empty prefix,
startup can leave only bootWinOk, so a strict image there must also witness
the initialized rest buckets. -/
def hkSavedRows (γr : ReadNames) (k0 : Nat) (S : backend.Data) : IProp GF :=
  iprop((∃ (A : List EntryModel) (u : Bool), srvRLogLb γr.raft A ∗
    ⌜uint.nat (metaIdx S) = A.length ∧
      (A = [] → restImgI γr k0 A S) ∧
      metaIs S (metaIdx S, metaTermOf S) ∧
      imageStOk (kvModel γr.kv A) (crevOf γr.kv A) ∧
      claimNum (backend.dget S go_etcd_io.etcd.server.v3.storage.schema.metaName go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) =
        kvClaim γr.kv A⌝ ∗
    mvcc.api.mvccImage S (kvModel γr.kv A) (crevOf γr.kv A) u) ∗
    (⌜metaIdx S = W64 0⌝ ∨ srvCIPair γr.raft.raft.cl (metaIdx S) (metaTermOf S)))

/-- I-L, I-B, I-F. The hook at a fixed stage of the active data owner. -/
def hkSaved (γr : ReadNames) (k0 n0 n : Nat) (P : backend.BParams) (S : backend.Data) : IProp GF :=
  iprop(srvHk γr k0 n0 P S ∗
    (hkSavedRows γr k0 S ∨ ⌜n < 3 ∧ bootWin S⌝) ∗
    (∃ m : Membership, confAt γr.raft.raft.cl (uint.nat (metaIdx S)) m ∗
      confRowW γr.raft.raft.cl (metaIdx S) S m) ∗
    dsRt γr.raft.raft.cl none S ∗ ⌜n < 2 → metaIdx S = W64 0 ∧ bkPreImageU S⌝)

/-- I-L. Tie the log witnesses before combining their rows. The membership
window k0 can be shorter than the boot log, since only bucket equality is
needed to transfer the lease writes. -/
theorem hkSavedRows_image (γ : SrvRaft) (γr : ReadNames) (k0 n0 : Nat)
    (P : backend.BParams) (S : backend.Data)
    (hp : ∀ b ∈ mvcc.restBuckets, P.RB b = true)
    (hbase : γr.raft = ⟨γ, [], W64 0⟩) (hpin : kvPin γ γr.kv) :
    srvRaftLogInv (GF := GF) γr.raft ∗ srvHk γr k0 n0 P S ∗ hkSavedRows γr k0 S ⊢
      srvImageOn γ (metaIdx S) S := by
  unfold hkSavedRows srvImageOn dbImageOn
  iintro ⟨#HL, Hk, ⟨%A, %u, #HA, %hf, Hm⟩, Hpair⟩
  obtain ⟨hi, hempty, hmeta, hok, hc⟩ := hf
  have hz : γr.raft.ai0 = W64 0 := by rw [hbase]
  ihave %hr := srvHk_rest_saved γr k0 n0 P S A hp hz hi $$ [$Hk $HA]
  ihave %hb := restModelAt_bk_inv γr k0 A (by rw [hpin.1, hz]; simp) $$ [$HL $HA]
  have hri : restImgI γr k0 A S := hr.elim id (fun h => hempty h.1)
  obtain ⟨⟨f, hf, hD⟩, ha⟩ := hri
  rw [hbase] at hb hD hf
  simp only [List.nil_append] at hb hD hf
  have he := restLeasesWith_bk_congrIL f (kvLeases γr.kv A).ids _ _ hb
  have hcl : γr.raft.raft.cl = γ.cl := by rw [hbase]
  rw [← hcl]
  iframe Hpair
  iexists γr.kv
  isplit
  · ipureintro; exact hpin
  iexists A, u
  rw [← hbase]
  iframe HA Hm
  ipureintro
  simp only [hbase, List.nil_append]
  refine ⟨?_, ⟨hmeta.1, ⟨_, hmeta.2⟩, ⟨f, hf, ?_⟩, ?_⟩, hok, hc⟩
  · rw [← hi]
    rw [show uint.Z (W64 0) = 0 from rfl]
    simp [uint.nat]
  · intro b hba hna
    rw [← he]
    exact hD b hba hna
  · rw [kvAuth_unmasked]
    exact ha

/-- I-B, I-F. The data owner's commit fact at this stage, with the first
start exception bounded above and the pre-Create condition bounded below. -/
theorem hkSaved_project (γ : SrvRaft) (γr : ReadNames) (k0 n0 n : Nat)
    (P : backend.BParams) (S : backend.Data)
    (hp : ∀ b ∈ mvcc.restBuckets, P.RB b = true)
    (hbase : γr.raft = ⟨γ, [], W64 0⟩) (hpin : kvPin γ γr.kv) :
    srvRaftLogInv (GF := GF) γr.raft ∗ hkSaved γr k0 n0 n P S ⊢
      (srvImageOn γ (metaIdx S) S ∨ ⌜n < 3 ∧ bootWin S⌝) ∗
      (∃ m : Membership, confAt γ.cl (uint.nat (metaIdx S)) m ∗ confRowW γ.cl (metaIdx S) S m) ∗
      dsRt γ.cl none S ∗ ⌜n < 2 → metaIdx S = W64 0 ∧ bkPreImageU S⌝ := by
  have he : γr.raft.raft.cl = γ.cl := by rw [hbase]
  unfold hkSaved
  rw [he]
  iintro ⟨HL, Hk, Hrow, Hconf, Hrt, Hpre⟩
  iframe Hconf Hrt Hpre
  icases Hrow with (Hr | Hb)
  · ileft
    iapply hkSavedRows_image γ γr k0 n0 P S hp hbase hpin
    iframe
  · iright; iexact Hb

/-- I-B. A hook saved after the startup window carries the strict certificate. -/
theorem hkSaved_closed (γ : SrvRaft) (γr : ReadNames) (k0 n0 n : Nat)
    (P : backend.BParams) (S : backend.Data)
    (hp : ∀ b ∈ mvcc.restBuckets, P.RB b = true)
    (hbase : γr.raft = ⟨γ, [], W64 0⟩) (hpin : kvPin γ γr.kv) (hn : 3 ≤ n) :
    srvRaftLogInv (GF := GF) γr.raft ∗ hkSaved γr k0 n0 n P S ⊢ dbCertS γ none S := by
  unfold dbCertS
  iintro H
  icases hkSaved_project γ γr k0 n0 n P S hp hbase hpin $$ H with ⟨Hi, Hc, Hr, -⟩
  iframe Hc Hr
  icases Hi with (Hi | %hb)
  · iexact Hi
  · exact False.elim (Nat.not_lt.mpr hn hb.1)


/-- I-L, I-F. A hidden non-meta bucket can change the pre-Create fact
while preserving the old hook's entire input. In particular this holds
for the key bucket under bridgeParams. -/
theorem hk_filter_gap (P : backend.BParams) (b : GoString)
    (hb : P.RB b = false) (hne : b ≠ go_etcd_io.etcd.server.v3.storage.schema.metaName)
    (S : backend.Data) (v : backend.BktData) :
    backend.rbData P (S.insert b v) = backend.rbData P S ∧
    metaIdx (S.insert b v) = metaIdx S ∧ ¬ bkPreImageU (S.insert b v) := by
  refine ⟨backend.rbData_insert_other v hb, ?_, ?_⟩
  · unfold metaIdx
    rw [backend.dget_insert, ite_eq_right hne]
  · intro h
    have hl := GMap.lookup_insert S b v
    rcases h with h | h
    · rw [h] at hl
      cases hl
    · rw [h, GMap.lookup_insert_ne _ _ (Ne.symm hne)] at hl
      cases hl

#print axioms hk_filter_gap
#print axioms srvHk_rest_saved
#print axioms hkSavedRows_image
#print axioms hkSaved_project
#print axioms hkSaved_closed

end Perennial.EtcdGrove.etcd_dist.Skel
