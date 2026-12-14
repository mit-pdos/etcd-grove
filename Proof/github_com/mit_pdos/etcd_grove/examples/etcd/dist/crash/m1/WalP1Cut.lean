/- Lean-first (no Rocq counterpart).

**The gate's crash endpoint from the crash callback's own facts** (I-W; convergence rule 1, producer and caller
compiled together; ledger W45 Addendum 12). `rnDurK_crash.law` hands its callback, at the one cut `j` the WAL's crash
keeps, `walRead (Hs.take j) = some σ ∧ walCommitLe (Hs.take j) ∧ walCommitMono (Hs.take j) ∧ walIdxLe … ∧ SnapPos …`:
facts **of that cut only**. With codex-1's `walBootFirst` of the kit's history (`P1Iface.hist`'s producer, prefix-closed),
those facts alone give `WalP1Gate.walP1_cutRest`'s endpoint (blank, or saved with `savedBootR`): the one fact is needed
at the cut's history (`Hs.take j`, mark `j`), not at every cut of `Hs`.

Defs tier: one lemma over proved lemmas. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalP1Gate

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalP1Gate

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs walAbsOfHist walNz)
open WalKeepR (savedBootR walSavedAbs)

section cut
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The one fact at the crash's cut** (I-W): the callback's cut facts (`walCommitMono (Hs.take j)`) and
`walBootFirst cl.bootLen Hs` give `walP1Fact` of the cut's history at mark `j` and boot bound 0. -/
theorem walP1Fact_cb (cl : Cluster) (id : w64) (md : Robust.WalMeta) (hmd : ∃ cid, md = walMetaEnc id cid)
    (Hs : WalHist) (j : Nat) (hj : j ≤ Hs.length) (hm : walCommitMono (Hs.take j))
    (hb : WalG2Prefix.walBootFirst cl.bootLen Hs) : walP1Fact cl id md (Hs.take j) j 0 := by
  have hl : (Hs.take j).length = j := by simp only [List.length_take]; omega
  refine ⟨hmd, by omega, fun h => absurd h (Nat.lt_irrefl 0), ?_⟩
  intro j' σ hj1 hj2 hne hσ
  have hjj : j' = j := by omega
  subst hjj
  have e : (Hs.take j').take j' = Hs.take j' := by rw [List.take_take, Nat.min_self]
  rw [e] at hne hσ
  exact WalG2Prefix.walBootFirst_floor_cut (WalG2Prefix.walBootFirst_take hb j') hm hne hσ

/-- **The crash's endpoint from the callback's facts** (I-W, I-F): `walP1_cutRest` at the cut's own history. The files
the crash keeps at `j` give `WalU.walRestRep` at the cut's state and the blank or saved (`savedBootR`) endpoint. -/
theorem walP1_cutRest_cb (a : WalA GF) (cl : Cluster) (id cid : w64) (md : Robust.WalMeta)
    (hmd : md = walMetaEnc id cid) (Hs : WalHist) (j : Nat) (σ : StorContents) (hj : j ≤ Hs.length)
    (hcb : walRead (Hs.take j) = some σ ∧ walCommitLe (Hs.take j) ∧ walCommitMono (Hs.take j) ∧
      walIdxLe (2 ^ 61 - 1) (Hs.take j) ∧ SnapPos (Hs.take j))
    (hb : WalG2Prefix.walBootFirst cl.bootLen Hs) :
    walFilesK a id cid 0 σ (Hs.take j) false ∗ □ (⌜walNz (Hs.take j) = []⌝ -∗ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walPreLone a.W a.dir)) ⊢
      WalU.walRestRep a (walAbsOfHist md (Hs.take j) j) ∗
        ⌜(walAbsOfHist md (Hs.take j) j = .made md [] 0) ∨
          (walSavedAbs (walAbsOfHist md (Hs.take j) j) ∧ (walAbsOfHist md (Hs.take j) j).contents? = some σ ∧
            savedBootR cl id (walAbsOfHist md (Hs.take j) j))⌝ := by
  obtain ⟨hσ, -, hm, -, -⟩ := hcb
  have hl : (Hs.take j).length = j := by simp only [List.length_take]; omega
  have e : (Hs.take j).take j = Hs.take j := by rw [List.take_take, Nat.min_self]
  have hf := walP1Fact_cb cl id md ⟨cid, hmd⟩ Hs j hj hm hb
  have hr := walP1_cutRest a cl id cid md hmd (Hs.take j) j 0 j σ hf (Nat.le_refl _) (by omega)
    (by rw [e]; exact hσ)
  rw [e] at hr
  iintro ⟨HF, #Hlo⟩
  ihave H := hr $$ [HF Hlo]
  · iframe HF; iexact Hlo
  icases H with ⟨Hrep, %hend⟩
  iframe Hrep
  ipureintro
  rcases hend with ⟨he, -⟩ | h
  · exact .inl he
  · exact .inr h

end cut

end WalP1Gate
end Skel
end etcd_dist
end EtcdGrove
end Perennial
