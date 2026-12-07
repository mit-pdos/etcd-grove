/- Lean-first (no Rocq counterpart).

# The restart slot's rows at `RowPh.init`, from the keep-form image (B4-R, B4R-W8, 2026-12-06)

`srvRowsInit_ofImage`: member `id`'s crash image `srvCrashImageAtK` (with the slot's two credits) gives the rows lent to
the restart at their first phase over outer binders `B` (`srvKeepRestart_alloc`'s inputs): the WAL row from the image's
`walImgRow` (`srvWalRow_files`'s converse), the backend row settled (`srvBkRow_init`), the closed payload's counters
`srvKBC` (the image's removal counter, at most one past the index, and a fresh durable-index floor `B.γf` at `0`), its
images `bkPayload` (the image's own `bkImg`), and fresh `token B.γt`, `srvLive B.γr`/`B.γr1`, `srvSnapPending B.γs`,
`srvHdlPending B.γhw` (in the WAL row's `.files` phase).
The backend row is formed at a mask holding the shared mode (`srvBkRow_init`), from the image's directory side of the
backend path (`nameDirF (backendPathOf dd) B.J db`, B4R-W9 route (3)); it also gives code's half of `db`'s claim
(`nameAtFQJ`). The image's other pieces come back beside the rows.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.KBStep
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.BackendKeep

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace crashK

open Iris Iris.BI Iris.ProofMode Fs backend bkImage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section rowsInit
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `onFs` of the shared mode is persistent. -/
instance onFs_osSharedInv_persistent (R : Roots) : Persistent (onFs (GF := GF) (osSharedInv R)) := by
  rcases hc : theFs GF with _ | c
  · rw [onFs_none hc]; infer_instance
  · rw [onFs_some hc]; infer_instance

/-- `confRowW` is persistent (its second case's `confAt` is). -/
instance confRowW_persistent (cl : Cluster) (i : w64) (D : backend.Data) (m : Membership) :
    Persistent (confRowW (GF := GF) cl i D m) := by
  unfold confRowW; infer_instance

/-- `bkImg` is persistent. -/
instance bkImg_persistent (γ : SrvRaft) (ρ : ReqNames) (i : w64) (A : List EntryModel) (D : backend.Data)
    (m : Membership) : Persistent (bkImg (GF := GF) γ ρ i A D m) := by
  unfold bkImg; infer_instance

/-- `bkImgAny` is persistent. -/
instance bkImgAny_persistent (γ : SrvRaft) (ρ : ReqNames) (D : backend.Data) :
    Persistent (bkImgAny (GF := GF) γ ρ D) := by
  unfold bkImgAny; infer_instance

open Classical in
/-- **The restart slot's rows at `RowPh.init`, from the keep-form image** (B4R-W8, 2026-12-06): see the file header.
`B` is the image's: its writer `ρ`, data `D`, records `σ`, WAL area (at the WAL directory), history, snapshot
directory `J`, file `i0`, cluster id and incarnation, and removal counter `γm`; its other names are fresh (`γt1`
arbitrary: no phase before the rename reads it). -/
theorem srvRowsInit_ofImage (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) (S : RaftState)
    (σ : StorContents) (i : w64) (A : List EntryModel) (D : backend.Data) (m : Membership)
    (M : GMap Loc MemStorNamesRec) :
    £ 2 ∗ srvCrashImageAtK γ ρ id dd S σ i A D m M ⊢ |==>
      ∃ (B : SrvRowsB GF) (γd : GName),
        ⌜B.ρo = ρ ∧ B.Dn = D ∧ B.σ = σ ∧ B.a.dir = srvWalDirOf dd ∧ γ.snapLoc id = some γd ∧
          ρ.rd.raft.raft = γ ∧ ρ.rd.kv.c0 = W64 0⌝ ∗
        (∀ E : CoPset, ⌜(↑osShN : CoPset) ⊆ E⌝ ={E}=∗
          srvRowsT id B (srvKBC B.γm B.γf B.Dn) (fun g => srvKBWF γ B.ρo B.γm B.γf g B.Dn) RowPh.init ∗
          □ srvRowsP dd B (bkPayload γ B.ρo B.Dn B.Dn) (fun g => srvKBWF γ B.ρo B.γm B.γf g B.Dn) RowPh.init ∗
          onFs (nameAtFQJ (config.backendPathOf dd) srvRowShare B.i0 B.J)) ∗
        walFilesH B.a ∗ (∃ qp, walAreaHeld B.a qp) ∗
        nodeVacant γ.cl id ∗ raftState γ.cl id S ∗ □ bkImg γ ρ i A D m ∗
        □ (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) ∗
        wal.crashImageR γ.cl S σ ∗ (letI : MemStorReg GF := ⟨γ.reg⟩; memStorRegAuth M) ∗
        walDanglingValid γ.cl (γ.snapLoc id) B.Hs ∗ (∃ c : Nat, snapRowB2 γ dd σ i γd c) ∗
        snapDirKeep (config.snapDirOf dd) γd (srvImageM γ) (fun j => monoNatLbOwn B.γm (uint.nat j + 1)) ∗
        snapDirPre (config.snapDirOf dd) γd (srvImageM γ) (fun j => monoNatLbOwn B.γm (uint.nat j + 1)) := by
  iintro ⟨Hlc, Him⟩
  iunfold srvCrashImageAtK at Him
  icases Him with ⟨Hv, Hrs, %hρ, #Hlog, %hi, #Hmv, #Hci, #Hconf, #Hcw, Hwi, Hreg, Hfl, Hsn⟩
  icases Hfl with ⟨%Hs, %a, %J, %i0, %cid, %iw, %hdir, Hwr, Hwh, Hheld, Hdg, Hbk, Hnd⟩
  icases Hsn with ⟨%γd, %γm, %c, ⟨%hsl, %hcb⟩, Hb2, Hsk, Hpre, Hmn⟩
  -- (D3, 2026-12-07) the stored index is `i` in both cases of the image (the alarm bucket is not the meta one)
  have hci : dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes = encMeta i := by
    rcases hi.2.1 with h | ⟨-, -, h⟩
    · exact h.1
    · have h1 := h.1
      rw [dget_insert] at h1
      have hne : go!"alarm" ≠ go_etcd_io.etcd.server.v3.storage.schema.metaName := by decide
      simpa [hne] using h1
  have hidx : metaIdxOf D = i := by
    letI := a.ext; letI := a.semOk; letI := a.has; exact metaIdxOf_encMeta hci
  -- (D3, 2026-12-07) SORRY: an image at index 0 without the alarm bucket gives no `bkImg` until `bkImg` gets the same
  -- disjunct (the parallel first-start payload change, another session's); then this is `hi` again
  have hiK : uint.Z i = uint.Z ρ.rd.raft.ai0 + A.length ∧ imageRestAt ρ.rd.kv γ.boot i (ρ.rd.raft.pre ++ A) D ∧
      imageStOk (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) ∧ bkImage.bkTermRow A D := by
    obtain ⟨h1, h2 | h2, h3, h4⟩ := hi
    · exact ⟨h1, h2, h3, h4⟩
    · sorry
  -- the image's own image facts: the payload's images and the rest's
  ihave #Himg : iprop(bkImg γ ρ i A D m) $$ []
  · iunfold bkImg
    iframe Hlog Hmv Hconf Hcw
    ipureintro; exact hiK
  ihave #Hany : iprop(bkImgAny γ ρ D) $$ []
  · iunfold bkImgAny
    iexists i, A, m
    iexact Himg
  -- the WAL row's pieces
  iunfold walImgRow at Hwr
  icases Hwr with ⟨Hfk, #Hok, Hcr⟩
  iunfold srvCrashRowsK at Hcr
  icases Hcr with ⟨Hct, #Hspn⟩
  -- the fresh names
  imod token_alloc (GF := GF) with ⟨%γt, Htk⟩
  imod srvLive_alloc (GF := GF) with ⟨%γr, Hl0⟩
  imod srvLive_alloc (GF := GF) with ⟨%γr1, Hl1⟩
  imod srvSnapPending_alloc (GF := GF) with ⟨%γs, Hsp⟩
  imod srvHdl_alloc (GF := GF) with ⟨%γhw, Hhp⟩
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%γf, Hfa, -⟩
  icases Hlc with ⟨Hc1, Hc2⟩
  imodintro
  iexists (⟨ρ, γm, γf, D, σ, Hs, a, J, i0, cid, iw, γt, γs, γt, γr, γr1, γhw⟩ : SrvRowsB GF), γd
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, hdir, hsl, hρ.1, hρ.2⟩
  isplitl [Hfk Hct Hhp Hbk Hnd Hmn Hfa Hc1 Hc2 Htk Hl0 Hl1 Hsp]
  · iintro %E %hE
    ihave HKT : iprop(srvKBC (GF := GF) γm γf D) $$ [Hmn Hfa]
    · iunfold srvKBC
      isplitl [Hmn]
      · iexists c
        iframe Hmn
        ipureintro; rw [hidx]; exact hcb
      · iexists 0
        iframe Hfa
        ipureintro; exact Nat.zero_le _
    imod srvBkRow_init (⟨ρ, γm, γf, D, σ, Hs, a, J, i0, cid, iw, γt, γs, γt, γr, γr1, γhw⟩ : SrvRowsB GF)
      (srvKBC γm γf D) (fun g => srvKBWF γ ρ γm γf g D) (config.backendPathOf dd) E hE
      $$ [Hbk Hnd HKT Hc1 Hc2 Htk Hl0 Hl1 Hsp] with ⟨Hrow, Hsh, Hnm⟩
    · isplitl [Hbk]; · iexact Hbk
      isplitl [Hnd]; · iexact Hnd
      isplitl [HKT]; · iexact HKT
      isplitl [Hc1]; · iexact Hc1
      isplitl [Hc2]; · iexact Hc2
      isplitl [Htk]; · iexact Htk
      isplitl [Hl0]; · iexact Hl0
      isplitl [Hl1]; · iexact Hl1
      iexact Hsp
    icases Hsh with #Hsh
    imodintro
    iframe Hnm
    isplitl [Hfk Hct Hhp Hrow]
    · iunfold srvRowsT
      simp only [RowPh.init, srvWalRowT]
      isplitl [Hfk Hct Hhp]
      · isplitl [Hfk]; · iexact Hfk
        iframe Hct Hhp
      · iexact Hrow
    · imodintro
      iunfold srvRowsP
      simp only [RowPh.init, srvWalRowP, srvBkRowP]
      isplitr
      · isplitr; · iexact Hok
        iexact Hspn
      · isplitr; · iexact Hsh
        iunfold bkPayload
        isplitr
        · imodintro; iexact Hany
        · imodintro; iexact Hany
  iframe Hwh Hheld Hv Hrs Himg Hci Hwi Hreg Hdg Hsk Hpre
  iexists c
  iexact Hb2

end rowsInit

end crashK
end EtcdGrove
end Perennial

end
