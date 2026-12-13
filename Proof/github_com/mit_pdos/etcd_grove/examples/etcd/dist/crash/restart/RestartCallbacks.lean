/- I-CU, I-W. The restart owner's updates preserve committed-read receipts. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalCatchUpDecide
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartCert

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs walAbsOfHist walNz walReadsOf SDK)
open Perennial.EtcdGrove.etcd_dist.Robust (keepTie bootFixOf)
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-W. Read cleanliness follows from monotonicity certified by the owner,
even if the code retains only a prefix of the actual raw history. -/
theorem c12_clean {Hl H : WalHist} (hp : Hl <+: H) (hd : walNeedsDrop Hl = false)
    (hm : walCommitMono H) : walNoDangling Hl := by
  have hmo := walCommitMono_take hm Hl.length
  rw [← List.prefix_iff_eq_take.mp hp] at hmo
  simpa only [walRestartHist_noDrop hd] using walNoDangling_restartHist hmo

/-- I-CU. The two Save sites use the same append argument. The origin of
the new read differs, but its boot image and receipt play the same roles. -/
theorem c12_cert_save (cl : Cluster) (S : RaftState) (sd : w64 → IProp GF)
    (md : Robust.WalMeta) (Hs0 Hl : WalHist) (st : HardStateM) (σ' : StorContents)
    (hpos : 0 < uint.nat st.Commit')
    (step : walCommitMono Hl → bootFixOf (GF := GF) cl S σ' ⊢
      ∀ (H : WalHist) (m : Nat),
        ⌜Hl <+: H ∧ walNz Hl = walNz H ∧ walRestOkR Hs0 md H m (walAbsOfHist md H m)⌝ -∗
        keepTie cl S H m -∗ keepTie cl S (H ++ [.save st []]) m ∗
        ⌜walRestOkR Hs0 md (H ++ [.save st []]) m (walAbsOfHist md (H ++ [.save st []]) m)⌝ ∗
        ⌜walRead (H ++ [.save st []]) = some σ' ∧ walNoDangling (H ++ [.save st []]) ∧
          walReadsOf (H ++ [.save st []]) = walReadsOf Hl ++ [σ']⌝) :
    bootFixOf cl S σ' ∗ walReadOk cl (fun j => SDK sd (uint.nat j)) σ' ⊢
      ∀ (H : WalHist) (m : Nat),
        ⌜Hl <+: H ∧ walNz Hl = walNz H ∧ walRestOkR Hs0 md H m (walAbsOfHist md H m)⌝ -∗
        keepTie cl S H m -∗ storeCertR cl sd (walAbsOfHist md H m) -∗
        keepTie cl S (H ++ [.save st []]) m ∗ storeCertR cl sd (walAbsOfHist md (H ++ [.save st []]) m) ∗
        ⌜walRestOkR Hs0 md (H ++ [.save st []]) m (walAbsOfHist md (H ++ [.save st []]) m)⌝ ∗
        ⌜Hl <+: H ∧ walRead (H ++ [.save st []]) = some σ' ∧ walNeedsDrop (H ++ [.save st []]) = false ∧
          walReadsOf (H ++ [.save st []]) = walReadsOf Hl ++ [σ']⌝ := by
  iintro ⟨#Hbf, #Hr⟩ %H %m %hf Ht #Hcert
  have hi := hf.2.2.2.1 H.length hf.2.2.2.2.2.1 (Nat.le_refl _)
  rw [List.take_length] at hi
  have hmo := walCommitMono_take hi.2.2.1 Hl.length
  rw [← List.prefix_iff_eq_take.mp hf.1] at hmo
  ihave Hstep := step hmo $$ Hbf
  icases Hstep $$ %H %m %hf Ht with ⟨Ht, %hok, %hr⟩
  have hw : Robust.walWrites (.save st []) = true := by
    simp [Robust.walWrites]
    exact Or.inr (Or.inr (fun hz => by rw [hz] at hpos; simp at hpos))
  iframe Ht
  isplitr
  · iapply storeCertR_write cl sd md H m (.save st []) σ' hf.2.2.2.2.2.1 hr.1 hw
    iframe Hcert Hr
  ipureintro
  exact ⟨hok, hf.1, hr.1, clean_of_noDangling hr.2.1, hr.2.2⟩

/-- I-CU. A snapshot above the commit adds a duplicate committed read.
Retain the old clean prefix for the subsequent deciding Save. -/
theorem c12_cert_snap (cl : Cluster) (S : RaftState) (sd : w64 → IProp GF)
    (md : Robust.WalMeta) (Hs0 Hl : WalHist) (σ : StorContents) (sm : SnapshotMetadataM)
    (hr : walRead Hl = some σ) (hd : walNeedsDrop Hl = false)
    (hrise : σ.commit < uint.nat sm.Index') (hroom : uint.nat sm.Index' < 2 ^ 61) :
    ⊢ ∀ (H : WalHist) (m : Nat),
      ⌜Hl <+: H ∧ walNz Hl = walNz H ∧ walRestOkR Hs0 md H m (walAbsOfHist md H m)⌝ -∗
      keepTie cl S H m -∗ storeCertR cl sd (walAbsOfHist md H m) -∗
      keepTie cl S (H ++ [.snap sm false]) m ∗ storeCertR cl sd (walAbsOfHist md (H ++ [.snap sm false]) m) ∗
      ⌜walRestOkR Hs0 md (H ++ [.snap sm false]) m (walAbsOfHist md (H ++ [.snap sm false]) m)⌝ ∗
      ⌜Hl <+: H ∧ walRead H = some σ ∧ walNoDangling H ∧
        walReadsOf (H ++ [.snap sm false]) = walReadsOf Hl ++ [σ]⌝ := by
  iintro %H %m %hf Ht #Hcert
  have hi := hf.2.2.2.1 H.length hf.2.2.2.2.2.1 (Nat.le_refl _)
  rw [List.take_length] at hi
  icases c12_snap cl S md Hs0 Hl σ sm false hr (c12_clean hf.1 hd hi.2.2.1) hrise (by omega)
    $$ %H %m %hf Ht with ⟨Ht, %hok, %hout⟩
  iframe Ht
  isplitr
  · iapply storeCertR_snap cl sd md H m sm false σ hf.2.2.2.2.2.1 hf.2.2.2.2.1 hout.1 hrise
    iexact Hcert
  ipureintro
  exact ⟨hok, hf.1, hout⟩

end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
