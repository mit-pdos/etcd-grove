/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M3; branch `robust-scaffold-crashx/2026-12-09`, not for landing).** The image rows of a born
member's crash (`I_comp_crash`'s born case, `compCrash_born`; plan `logs/h7/crashbody/assembly-plan.md`, items (X1) and
(X2)):

* `compRestD_crash` (X1): the data rows `compRestD` at the crashed generation `L` (from the data payload, `compKBRows.law`)
  and the id issuer's crash start give the rows at the next generation `L'`, at a fresh storage registry `γm'`, with the
  registry's (empty) authority. The restart's facts move by `crashK.restartFactsK` (the slot's crash: `idPfxInv_crash`,
  then the registry); the other rows are ghost state, the same at every generation and at every registry (as
  `crashK.imageRowsK` and `bkImgAny_ctx`).
* `crashImageR_of_rnDurK` (X2): the WAL's crash image `wal.crashImageR` at `L'` from `rnDurK_crash.law`'s post at `L`
  (the pure facts, the snapshot certificate and the committed log).
* `compRestI_crash`: the two joined by `compRestI_split`.

Defs tier: lemmas only (no `wp_proof`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompRealize
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.CrashImageKRF

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section image
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt] [Hi : HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **An image's data rows across a crash, at a fresh registry** (X1): the rows `compRestD` at the crashed generation
`L` and registry `γm`, with the id issuer's crash start (consumed), give the rows at the next generation `L'` and a fresh
registry `γm'`, with the registry's authority (`slotProtoI`'s). The restart's facts by `crashK.restartFactsK` (which
also gives raft's names at the start, `ρo.rd.raft = ⟨_, [], 0⟩`); the other rows read neither the generation nor the
registry. -/
theorem compRestD_crash (C : MemberCl) (id : w64) (L L' : GooseLocalGS GF) (γm : GName) (D : backend.Data) :
    ⊢ compRestD (hG := ⟨G, atCtx L⟩) C id γm D -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtx L)) (gooseIdIssueGS (L := atCtx L')) ={⊤}=∗
      ∃ γm' : GName, compRestD (hG := ⟨G, atCtx L'⟩) C id γm' D ∗
        (letI : MemStorReg GF := ⟨γm'⟩; ∃ M : GMap Loc MemStorNamesRec,
          memStorRegAuth (hG := (⟨G, atCtx L'⟩ : HeapGS HasLC.hasLC GF)) M) := by
  iintro Hd Hic
  iunfold compRestD at Hd
  icases Hd with ⟨%ρo, %Hk, Hrf, %i, %A, %m, %Hr, Hlb, %Hi, Hmv, Hci, Hca, Hcw, Hrk, %Htr⟩
  imod crashK.restartFactsK (G := G) L L' { C.γ with reg := γm } ρo id $$ Hrf Hic with
    ⟨%r, %hρ, -, Hrf', Hreg⟩
  have hlb : srvRLogLb (GF := GF) ρo.rd.raft A ⊢
      srvRLogLb (GF := GF)
        (⟨{ ({ C.γ with reg := γm } : SrvRaft) with reg := r }, [], W64 0⟩ : ServerRaftNames) A := by
    rw [hρ.1]; exact .rfl
  have hci : iprop(⌜i = W64 0⌝ ∨ srvCIPair (hG := ⟨G, atCtx L⟩) C.γ.cl i (metaTermOf D)) ⊢
      iprop(⌜i = W64 0⌝ ∨ srvCIPair (hG := ⟨G, atCtx L'⟩) C.γ.cl i (metaTermOf D)) := .rfl
  have hcw : confRowW (hG := ⟨G, atCtx L⟩) C.γ.cl i D m ⊢ confRowW (hG := ⟨G, atCtx L'⟩) C.γ.cl i D m := .rfl
  have hrk : rkCert (hG := ⟨G, atCtx L⟩) C.γ.cl (metaRaftTermOf D) ⊢
      rkCert (hG := ⟨G, atCtx L'⟩) C.γ.cl (metaRaftTermOf D) := .rfl
  have hi' := Hi
  rw [hρ.1] at hi'
  imodintro
  iexists r
  isplitr [Hreg]
  · iunfold compRestD
    iexists { ρo with rd := { ρo.rd with raft := ⟨{ ({ C.γ with reg := γm } : SrvRaft) with reg := r }, [], W64 0⟩ } }
    isplitr; · ipureintro; exact Hk
    isplitl [Hrf']; · iexact Hrf'
    iexists i, A, m
    isplitr; · ipureintro; exact ⟨rfl, hρ.2⟩
    isplitl [Hlb]; · iapply hlb; iexact Hlb
    isplitr; · ipureintro; exact hi'
    isplitl [Hmv]
    · icases Hmv with ⟨%u, Hu⟩
      iexists u
      iapply (mvcc.api.mvccImage_gen G L L' D _ _ u).1
      iexact Hu
    isplitl [Hci]; · iapply hci; iexact Hci
    isplitl [Hca]; · iexact Hca
    isplitl [Hcw]; · iapply hcw; iexact Hcw
    isplitl [Hrk]; · iapply hrk; iexact Hrk
    ipureintro; exact Htr
  iexists ∅
  iunfold memStorRegAuth
  iExactEq Hreg; rfl

/-- **The WAL's crash image from raft's durable crash** (X2): `rnDurK_crash.law`'s post at the crashed generation `L`
(its pure facts, the snapshot certificate, the committed log) gives the WAL's crash image `wal.crashImageR` at the next
generation `L'` (ghost state only). -/
theorem crashImageR_of_rnDurK (L L' : GooseLocalGS GF) (cl : Cluster) (S : RaftState) (σ : StorContents)
    (l : List LogEntry) (h : StorageHoldsHF S σ ∧ σ.b ≤ l.length ∧ DurAgrees S l ∧ walReadFacts σ) :
    walSnapCert (hG := ⟨G, atCtx L⟩) cl σ ∗ isCommittedLogLb (GF := GF) cl l ⊢
      wal.crashImageR (hG := ⟨G, atCtx L'⟩) cl S σ := by
  have hsc : walSnapCert (hG := ⟨G, atCtx L⟩) cl σ ⊢ walSnapCert (hG := ⟨G, atCtx L'⟩) cl σ := .rfl
  obtain ⟨h1, h2, h3, h4⟩ := h
  iintro ⟨Hsc, Hcl⟩
  iunfold wal.crashImageR
  isplitr; · ipureintro; exact ⟨h1, h4⟩
  isplitl [Hsc]; · iapply hsc; iexact Hsc
  iexists l
  isplitl [Hcl]; · iexact Hcl
  ipureintro; exact ⟨h2, h3⟩

/-- **An image's rows across a born member's crash** (X1 and X2 joined by `compRestI_split`): the data rows at `L` (from
the data payload), the id issuer's crash start and `rnDurK_crash.law`'s post at `L` give `compRestI` at the next
generation `L'`, at a fresh registry with its authority. -/
theorem compRestI_crash (C : MemberCl) (id : w64) (L L' : GooseLocalGS GF) (γm : GName) (D : backend.Data)
    (S : RaftState) (σ : StorContents) (l : List LogEntry)
    (h : StorageHoldsHF S σ ∧ σ.b ≤ l.length ∧ DurAgrees S l ∧ walReadFacts σ) :
    ⊢ compRestD (hG := ⟨G, atCtx L⟩) C id γm D -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtx L)) (gooseIdIssueGS (L := atCtx L')) -∗
      walSnapCert (hG := ⟨G, atCtx L⟩) C.γ.cl σ -∗ isCommittedLogLb (GF := GF) C.γ.cl l ={⊤}=∗
      ∃ γm' : GName, compRestI (hG := ⟨G, atCtx L'⟩) C id γm' σ D S ∗
        (letI : MemStorReg GF := ⟨γm'⟩; ∃ M : GMap Loc MemStorNamesRec,
          memStorRegAuth (hG := (⟨G, atCtx L'⟩ : HeapGS HasLC.hasLC GF)) M) := by
  iintro Hd Hic Hsc Hcl
  imod compRestD_crash C id L L' γm D $$ Hd Hic with ⟨%γm', Hd', Hreg⟩
  ihave Hw := crashImageR_of_rnDurK L L' C.γ.cl S σ l h $$ [Hsc Hcl]
  · isplitl [Hsc]
    · iexact Hsc
    · iexact Hcl
  imodintro
  iexists γm'
  isplitl [Hd' Hw]
  · iapply (compRestI_split (hG := ⟨G, atCtx L'⟩) C id γm' σ D S).2
    isplitl [Hd']
    · iexact Hd'
    · iexact Hw
  iexact Hreg

end image

end Robust
end etcd_dist
end EtcdGrove
end Perennial
