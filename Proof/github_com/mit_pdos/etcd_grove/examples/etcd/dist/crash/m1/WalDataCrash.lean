/- Lean-first (no Rocq counterpart).

**The unborn stores' crash** (milestone 1, row 2 of the WAL group: `FreshSpecs.crashU`/`crashR`'s store part; d4 hSC,
2026-12-11; I-W, I-B, I-F; `wal.go:1521-1533`, `wal.go:269-283`, `tx.go:615-624`). One crash of the file system,
split between the WAL area and the data root (`walU_crashGlue`), then the data store's crash core
(`dataU_crashCore`, d4-m1-data's `DataUCrash.lean`, statement fixed at `0886733892`; a hypothesis here,
`dataCrashCoreU.law`, so that this module does not rest on the data side's proof in progress). Before `Create`'s
commit the client's half of the WAL's state crosses by `walAbsCrash`; after it the store's mark says the WAL is
`made md [] 0`, which a crash keeps. Credits: the data core's two, of the four the facade gives.

Defs tier: the data core is a hypothesis; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalU
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalULend
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUMaps
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.FsExts

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust (atCtxD WalAbs walAbsCrash)

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj] [HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **The data store's crash core** (`dataU_crashCore`'s statement, verbatim, d4-m1-data `0886733892`,
`crash/m1/DataUCrash.lean:150`): taken as a hypothesis by the composition. -/
abbrev dataCrashCoreU.law : Prop :=
  ∀ (Q : OsState → OsState → Prop) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (γd : GName) (q : Qp)
    (dd : DA) (R : Roots) (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd),
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ dataInvU c (img L) γd -∗ PreDU L γd -∗ dataAbsU γd q dd -∗ £ 2 -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      ∃ d' : DA, ⌜dataCrashC dd d'⌝ ∗ RestDU c img L' d'

/-- The data core holds (`dataU_crashCore`, d4-m1-data `0e3dd4dd13`, sorry-free). -/
theorem dataCrashCoreU_holds : dataCrashCoreU.law (GF := GF) :=
  fun Q hQ L L' V' c img γd q dd R hfs hdf => dataU_crashCore Q hQ L L' V' c img γd q dd R hfs hdf

end crash

section comp
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj] [HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **The stores' crash, keyed** (`walU_crashGlue` then the data core): from the WAL store's key `walKeyU γw k w` (the
client's half before `Create`'s commit, `k = false`; the store's mark after it, `k = true`) and the data store's
pieces, both stores at rest in the next generation. Two credits, the data core's (the hSC lead's credit decision,
2026-12-11: each core demands what it uses). -/
theorem walData_crashK (hcore : dataCrashCoreU.law (GF := GF)) (cl : Cluster) (ℓ : WalU.WalLoc) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (hdd : c.dd = ℓ.dd) (hfs : ∃ cx, theFs GF = some cx)
    (L L' : GooseLocalGS GF) (V' : Hist) (γw γd : GName) (q : Qp) (k : Bool) (w : WalAbs) (dd : DA) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ WalU.walInvU ℓ γw -∗ dataInvU c (img L) γd -∗ WalU.preW γw -∗ WalU.walUnlentU γw -∗ PreDU L γd -∗ WalU.walKeyU γw k w -∗
      dataAbsU γd q dd -∗ £ 2 -∗ crashed (hC := (atCtx L).goose_crashGS) -∗
      Fs.crashRest etcdCQ (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtx L)) (gooseIdIssueGS (L := atCtx L')) -∗
      Fs.osInv (L := atCtx L') ={⊤}=∗
      ∃ (w0 w' : WalAbs) (d' : DA),
        ⌜walAbsCrash w0 w' ∧ (k = false → w0 = w) ∧ (k = true → ∃ md, w0 = .made md [] 0) ∧
          dataCrashP (skelK (GF := GF) cl) dd d'⌝ ∗
        WalU.walRestW (hG := ⟨G, atCtx L'⟩) ℓ w' ∗ RestDU c img L' d' := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iintro #Himg #Hwi #Hdi Hpw Hun Hpd Hk Hda Hlc #Hcr Hrest Hic #Hos
  ihave ⟨#Hdi, %R, #Hsh, %hdf⟩ : iprop(dataInvU c (img L) γd ∗ ∃ R : Roots, Fs.osSharedInv (L := atCtx L) R ∗
      ⌜DirFits c.dd⌝) $$ [Hdi]
  · iframe Hdi
    iunfold dataInvU at Hdi
    icases Hdi with ⟨%g, -, #Hs⟩
    iunfold dataStoreInvU at Hs
    icases Hs with ⟨-, #HH, -, %hne⟩
    iunfold dataHU at HH
    icases HH with ⟨-, -, #Hsi, -⟩
    iexists g.R
    iframe Hsi
    ipureintro; exact hne.2
  imod WalU.walU_crashGlue L L' ℓ etcdCQ (fun st st' h => h.2) V' R γw k w
      $$ Hwi Hpw Hun Hk Hcr Hos Hsh Hrest with ⟨%w0, %w', %hw, Hwr, Hin⟩
  imod hcore etcdCQ (fun st st' h => h.1) L L' V' c img γd q dd R hfs hdf $$ Himg Hdi Hpd Hda Hlc Hcr [Hin] Hic
    with ⟨%d', %hdc, Hdr⟩
  · iunfold WalU.dataIn at Hin
    iunfold dataInU
    rw [hdd]
    iexact Hin
  imodintro
  iexists w0, w', d'
  iframe Hwr Hdr
  ipureintro
  exact ⟨hw.1, hw.2.1, hw.2.2.1, dataCrashP_of_holds cl dd d' hdc⟩

/-- **`FreshSpecs.crashU`'s store part** (before `Create`'s commit; I-W, I-B, I-F, D3-13/D3-16): the WAL's state crosses
by `walAbsCrash`; the data store, given `preFinU` (`Finalize`, `bootstrap.go:126`, has not run), crashes by
`dataU_crashCoreU` to a pre-`Create` backend (`dataCrashCU`, the skeleton's `dataCrashPU` through `dataCrashPU_of_holds`). -/
theorem walData_crashU (cl : Cluster) (ℓ : WalU.WalLoc) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (hdd : c.dd = ℓ.dd) (hfs : ∃ cx, theFs GF = some cx)
    (L L' : GooseLocalGS GF) (V' : Hist) (γw γd : GName) (q : Qp) (w : WalAbs) (dd : DA) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ WalU.walInvU ℓ γw -∗ dataInvU c (img L) γd -∗ WalU.preW γw -∗ WalU.walUnlentU γw -∗ PreDU L γd -∗
      preFinU γd -∗ walAbsU (GF := GF) γw (1 : Qp).half w -∗
      dataAbsU γd q dd -∗ £ 2 -∗ crashed (hC := (atCtx L).goose_crashGS) -∗
      Fs.crashRest etcdCQ (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtx L)) (gooseIdIssueGS (L := atCtx L')) -∗
      Fs.osInv (L := atCtx L') ={⊤}=∗
      ∃ (w' : WalAbs) (d' : DA), ⌜walAbsCrash w w' ∧ dataCrashPU (skelK (GF := GF) cl) dd d' ∧
          (w' = .none ∨ ∃ md, w' = .made md [] 0)⌝ ∗
        WalU.walRestW (hG := ⟨G, atCtx L'⟩) ℓ w' ∗ RestDU c img L' d' := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iintro #Himg #Hwi #Hdi Hpw Hun Hpd Hpf Hw Hda Hlc #Hcr Hrest Hic #Hos
  ihave ⟨#Hdi, %R, #Hsh, %hdf⟩ : iprop(dataInvU c (img L) γd ∗ ∃ R : Roots, Fs.osSharedInv (L := atCtx L) R ∗
      ⌜DirFits c.dd⌝) $$ [Hdi]
  · iframe Hdi
    iunfold dataInvU at Hdi
    icases Hdi with ⟨%g, -, #Hs⟩
    iunfold dataStoreInvU at Hs
    icases Hs with ⟨-, #HH, -, %hne⟩
    iunfold dataHU at HH
    icases HH with ⟨-, -, #Hsi, -⟩
    iexists g.R
    iframe Hsi
    ipureintro; exact hne.2
  imod WalU.walU_crashGlue L L' ℓ etcdCQ (fun st st' h => h.2) V' R γw false w
      $$ Hwi Hpw Hun [Hw] Hcr Hos Hsh Hrest with ⟨%w0, %w', %hw, Hwr, Hin⟩
  · iunfold WalU.walKeyU; simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hw
  imod dataU_crashCoreU etcdCQ (fun st st' h => h.1) L L' V' c img γd q dd R hfs hdf
      $$ Himg Hdi Hpd Hpf Hda Hlc Hcr [Hin] Hic with ⟨%d', %hdc, Hdr⟩
  · iunfold WalU.dataIn at Hin
    iunfold dataInU
    rw [hdd]
    iexact Hin
  obtain ⟨hc, h0, -, hu⟩ := hw
  obtain rfl := h0 rfl
  have e := WalU.walAbsCrash_unsaved hu hc
  imodintro
  iexists w', d'
  iframe Hwr Hdr
  ipureintro
  exact ⟨hc, dataCrashPU_of_holds cl dd d' hdc, e ▸ hu⟩

/-- **`FreshSpecs.crashR`'s store part** (after `Create`'s commit, the store's mark `walHandedU`): the WAL survives as
`made md [] 0` (a created WAL with no `Save` crashes to itself, `walAbsCrash_unsaved`). -/
theorem walData_crashR (hcore : dataCrashCoreU.law (GF := GF)) (cl : Cluster) (ℓ : WalU.WalLoc) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (hdd : c.dd = ℓ.dd) (hfs : ∃ cx, theFs GF = some cx)
    (L L' : GooseLocalGS GF) (V' : Hist) (γw γd : GName) (q : Qp) (dd : DA) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ WalU.walInvU ℓ γw -∗ dataInvU c (img L) γd -∗ WalU.preW γw -∗ WalU.walUnlentU γw -∗ PreDU L γd -∗ WalU.walHandedU (GF := GF) γw -∗
      dataAbsU γd q dd -∗ £ 2 -∗ crashed (hC := (atCtx L).goose_crashGS) -∗
      Fs.crashRest etcdCQ (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtx L)) (gooseIdIssueGS (L := atCtx L')) -∗
      Fs.osInv (L := atCtx L') ={⊤}=∗
      ∃ (md : Perennial.EtcdGrove.Robust.WalMeta) (d' : DA), ⌜dataCrashP (skelK (GF := GF) cl) dd d'⌝ ∗
        WalU.walRestW (hG := ⟨G, atCtx L'⟩) ℓ (.made md [] 0) ∗ RestDU c img L' d' := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iintro #Himg #Hwi #Hdi Hpw Hun Hpd Hw Hda Hlc #Hcr Hrest Hic #Hos
  imod walData_crashK hcore cl ℓ c img hdd hfs L L' V' γw γd q true .none dd
      $$ Himg Hwi Hdi Hpw Hun Hpd [Hw] Hda Hlc Hcr Hrest Hic Hos with ⟨%w0, %w', %d', %h, Hwr, Hdr⟩
  · iunfold WalU.walKeyU; simp only [↓reduceIte]; iexact Hw
  obtain ⟨hc, -, h1, hd⟩ := h
  obtain ⟨md, rfl⟩ := h1 rfl
  have e := WalU.walAbsCrash_unsaved (.inr ⟨md, rfl⟩) hc
  subst e
  imodintro
  iexists md, d'
  iframe Hwr Hdr
  ipureintro; exact hd

/-- **The stores' crash with the WAL lent** (`FreshSpecs`' crash after `StartNode`'s lend, the WAL's part of arm `B` of
raft's lender; the hSC lead's crashRS contract and credit decision (ii) of 2026-12-11): the WAL lent core
(`walU_lentCore`, one credit: its one open of raft's durability also gives raft's initial state) then the data core
(two): the WAL survives as `made md [] 0`, raft at its initial state. Three credits: exactly what the cores use. -/
theorem walData_crashL (hcore : dataCrashCoreU.law (GF := GF)) (cl : Cluster) (ℓ : WalU.WalLoc) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (hdd : c.dd = ℓ.dd) (hfs : ∃ cx, theFs GF = some cx)
    (L L' : GooseLocalGS GF) (V' : Hist) (γw γd : GName) (q : Qp) (dd : DA) (γ : SrvRaft) (id : w64)
    (νk : WalNamesK GF) (h : WalH GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    letI := srvStor (GF := GF) γ;
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ dataInvU c (img L) γd -∗ WalU.preW γw -∗ PreDU L γd -∗ WalU.walLentR ℓ γw h -∗ rnDurInvK γ id νk h -∗
      token (GF := GF) νk.tk -∗ token (GF := GF) νk.ν.stop -∗
      ghostVar (GF := GF) νk.ν.view (1 : Qp).half (rnViewK0, true) -∗
      dataAbsU γd q dd -∗ £ 3 -∗ crashed (hC := (atCtx L).goose_crashGS) -∗
      Fs.crashRest etcdCQ (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtx L)) (gooseIdIssueGS (L := atCtx L')) -∗
      Fs.osInv (L := atCtx L') ={⊤}=∗
      ∃ (md : Perennial.EtcdGrove.Robust.WalMeta) (d' : DA), ⌜dataCrashP (skelK (GF := GF) cl) dd d'⌝ ∗
        WalU.walRestW (hG := ⟨G, atCtx L'⟩) ℓ (.made md [] 0) ∗ RestDU c img L' d' ∗
        raftState γ.cl id RaftState.init := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  letI := srvStor (GF := GF) γ
  iintro #Himg #Hdi Hpw Hpd Hlr #Hd Htk Hst Hv Hda Hlc #Hcr Hrest Hic #Hos
  ihave ⟨#Hdi, %R, #Hsh, %hdf⟩ : iprop(dataInvU c (img L) γd ∗ ∃ R : Roots, Fs.osSharedInv (L := atCtx L) R ∗
      ⌜DirFits c.dd⌝) $$ [Hdi]
  · iframe Hdi
    iunfold dataInvU at Hdi
    icases Hdi with ⟨%g, -, #Hs⟩
    iunfold dataStoreInvU at Hs
    icases Hs with ⟨-, #HH, -, %hne⟩
    iunfold dataHU at HH
    icases HH with ⟨-, -, #Hsi, -⟩
    iexists g.R
    iframe Hsi
    ipureintro; exact hne.2
  ihave Hlc : £ (1 + 2) $$ Hlc
  icases lc_split.1 $$ Hlc with ⟨Hl1, Hlc⟩
  imod WalU.walU_lentCore L L' ℓ etcdCQ (fun st st' h => h.2) V' R γw γ id νk h
      $$ Hpw Hlr Hd Htk Hst Hv Hl1 Hcr Hos Hsh Hrest with ⟨Hrs, %md, Hwr, Hin⟩
  imod hcore etcdCQ (fun st st' h => h.1) L L' V' c img γd q dd R hfs hdf $$ Himg Hdi Hpd Hda Hlc Hcr [Hin] Hic
    with ⟨%d', %hdc, Hdr⟩
  · iunfold WalU.dataIn at Hin
    iunfold dataInU
    rw [hdd]
    iexact Hin
  imodintro
  iexists md, d'
  iframe Hwr Hdr Hrs
  ipureintro
  exact dataCrashP_of_holds cl dd d' hdc

end comp

end Skel
end etcd_dist
end EtcdGrove
end Perennial
