/- Lean-first (no Rocq counterpart).

(4(b) steps 5-6, A3, run 15) **The restart store's instance of `bootRestartG.lensA`** (the lens at a backend ahead of
the WAL's commit, P8/P8.1/R9-2/`CIf`/P10-1/P10-2/P12-1/P13-1, coordinator-E #84): the write kit's posts `Qsv`, `Qsn`,
`Qcl`, `KB` for the store, `hkit`, `hA`, `hB`, and `bootRestartG.lensA_storeR`.

- `catchUpRest`: the first open's result (`walRestartPostR`) less code's history, which the records' updates move.
- `catchUpQsv`: `Save(st, nil)`'s commit, case (A)'s arm (the history at `walRestartHist o.Hs`, `inLog`) or case (B)'s
  (after the snapshot record, not `inLog`); `hA` refutes the second with the read's fact `CIf` (P12-1).
- `catchUpQsn`, `catchUpQcl`: case (B)'s `SaveSnapshot` and `Close` commits.
- `catchUpKB`: what `hB` returns, exactly (`hB` is the identity); `catchUpStore_reopen` (the kit's `reopenK`) builds it.

Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestartLens
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartR

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc WalFs go_etcd_io.raft.v3
  go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- **The WAL's lent entries are contiguous above its snapshot** (`catchUpKit`'s index fact), from the read's facts:
the read's entries are the lent ones unwrapped, its base the snapshot's pair. -/
theorem catchUp_entsIdx {σ : StorContents} {so : Option SnapC} {ents : List EntryM} (hf : walReadFacts σ)
    (hp : snapPairOf (so.map SnapC.model) = basePair σ) (he : ents.map walEntUnwrap = σ.ents) :
    ∀ (k : Nat) (e : EntryM), ents[k]? = some e →
      uint.nat e.Index' = uint.nat (snapPairOf (so.map SnapC.model)).1 + k + 1 := by
  intro k e hk
  have h1 : σ.ents[k]? = some (walEntUnwrap e) := by rw [← he, List.getElem?_map, hk]; rfl
  have h2 := hf.1 k _ h1
  rw [walEntUnwrap_index] at h2
  rw [hp]
  have hb : uint.nat (basePair σ).1 = σ.b := rfl
  rw [hb]; omega

/-- **`catchUpInLog_σ`'s converse**: Go's `inLog` over the read gives it over the lent entries. -/
theorem catchUpInLog_of_σ {σ : StorContents} {so : Option SnapC} {ents : List EntryM} {ci ciTerm : w64}
    (hp : snapPairOf (so.map SnapC.model) = basePair σ) (he : ents.map walEntUnwrap = σ.ents)
    (hidx : ∀ (k : Nat) (e : EntryM), ents[k]? = some e →
      uint.nat e.Index' = uint.nat (snapPairOf (so.map SnapC.model)).1 + k + 1)
    (h : catchUpInLogσ σ (uint.nat ci) ciTerm) : catchUpInLog so ents ci ciTerm := by
  obtain ⟨h1, h2, h3⟩ := h
  have hb : uint.nat (basePair σ).1 = σ.b := rfl
  have hσl : σ.ents.length = ents.length := by rw [← he, List.length_map]
  unfold StorContents.last at h2
  have hlen : 0 < ents.length := by omega
  obtain ⟨e, hlast⟩ : ∃ e, ents[ents.length - 1]? = some e :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hei := hidx _ _ hlast
  rw [hp, hb] at hei
  refine ⟨e, by rw [List.getLast?_eq_getElem?]; exact hlast, ?_, ?_, ?_⟩
  · rw [hp, hb]; exact h1
  · omega
  · rw [hp, hb, ← h3, ← he, List.getElem?_map, Option.map_map]
    congr 1
    funext x
    exact (walEntUnwrap_term x).symm

/-- **A conf state of the data `D`'s members exists** (`v3ConfStateIs_of_keys` at the decoded members' ids), when `D`'s
members bucket is a decoded backend's. What case (A)'s hook takes (catch-up's case (A) builds no conf state). -/
theorem v3ConfStateIs_exists (D : backend.Data) (bk : GMap GoString backend.BktData)
    (hdec : membership.membersDecode bk)
    (hDm : (D.lookup go!"members").getD ∅ = (bk.lookup go!"members").getD ∅) :
    ∃ cs : ConfStateM, v3ConfStateIs D cs := by
  obtain ⟨hm, hr⟩ := hdec
  obtain ⟨ms, hms, hndms⟩ := bootR_members_list _ hm
  obtain ⟨rs, hrs⟩ := bootR_removed_list _ hr
  obtain ⟨h1, -⟩ := membership.membersOf_decode_holds (bk.lookup go!"members")
    (bk.lookup go!"members_removed") ms rs hms hndms hrs
  have hdecE : membership.membersOfBk bk =
      membership.membersOf (bk.lookup go!"members") (bk.lookup go!"members_removed") := rfl
  refine ⟨_, v3ConfStateIs_of_keys D bk ⟨hm, hr⟩ hDm (ms.map (·.id)) ?_ hndms⟩
  intro k
  rw [hdecE, ← Option.isSome_map (f := (·.2)), h1 k, Option.isSome_map, List.find?_isSome]
  simp only [decide_eq_true_eq, List.mem_map]

/-- Catch-up's history is not empty (it ends with `Save(st, nil)`). -/
theorem catchUpRes_snd_ne (σ : StorContents) (Hs : WalHist) (ci t rt : w64) (cs : ConfStateM) (al : Bool) :
    (catchUpRes σ Hs ci t rt cs al).2 ≠ [] := by
  unfold catchUpRes; split <;> simp

/-- **Case (B)'s result** (not `inLog`): the snapshot record's read, at `(ci, t)` with no entry. -/
theorem catchUpRes_B {σ : StorContents} {Hs : WalHist} {ci t rt : w64} {cs : ConfStateM} {al : Bool}
    (hn : ¬ catchUpInLogσ σ (uint.nat ci) t) :
    catchUpRes σ Hs ci t rt cs al =
      (⟨catchUpHS σ.hs ci t rt, some (SnapshotM.mk [] (catchUpMeta cs ci t)), entryID.mk t ci, []⟩,
        walRestartHist Hs ++ [WalOpG.snap (catchUpMeta cs ci t) al, WalOpG.save (catchUpHS σ.hs ci t rt) []]) := by
  unfold catchUpRes; simp only [hn, ↓reduceIte]

end pure

section lens
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]
variable [walpb_sem : go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]
variable [raftpb_sem : go_etcd_io.raft.v3.raftpb.Assumptions]
include walpb_sem raftpb_sem

/-- **The first open's result less code's history** (`walRestartPostRA` without its `walHistH`): what catch-up's
records leave alone. -/
def catchUpRest (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF)
    (o : WalRPh) (md : WalMeta) (h : WalH GF) : IProp GF :=
  iprop(walHdlS γhw h ∗ ⌜h.γ.inc = o.iw ∧ h.md = md ∧ md = walMetaEnc o.ic.1 o.ic.2⌝ ∗
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok ∗
    ghostVar γw (1 : Qp).half o.drop.w ∗ walHdlP γhw2 ∗ ghostVar γk (1 : Qp).half (o.iw, o.Hs, true, o.ic) ∗
    srvWalKeep h)

theorem walRestartPostRA_rest (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds : GName)
    (tok : IProp GF) (o : WalRPh) (Hh : WalHist) (md : WalMeta) (h : WalH GF) :
    walRestartPostRA a X γw γk γhw γhw2 γnm γds tok o Hh md h ⊣⊢
      catchUpRest a X γw γk γhw γhw2 γnm γds tok o md h ∗ walHistH h Hh true := by
  unfold walRestartPostRA catchUpRest
  constructor
  · iintro ⟨HS, Hp, Hst, Hg, Hp2, Hk, HH, Hkp⟩
    iframe HS Hp Hst Hg Hp2 Hk HH Hkp
  · iintro ⟨⟨HS, Hp, Hst, Hg, Hp2, Hk, Hkp⟩, HH⟩
    iframe HS Hp Hst Hg Hp2 Hk HH Hkp

/-- **`Save(st, nil)`'s commit in the store's kit** (`lensA.Qsv`): code's history `walHistH` and the caller's state
`Qa` past the record, the raft term `rt` the record carries (certified), the rest of the first open's result, the
slot's quarter of `γhw2` and the area's frame; then case (A)'s arm (the record appended to `walRestartHist o.Hs`, the
read `inLog`: the handle's length bound, the backend's resources and a conf state of `D` for `hA`) or case (B)'s (the
record after the snapshot record, not `inLog`). -/
def catchUpQsv (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF)
    (o : WalRPh) (σ : StorContents) (md : WalMeta) (cl : Cluster) (i t : w64) (D : backend.Data)
    (Qa : WalHist → IProp GF) (w : Loc) (γs : WalFs.WalShN) (be : GoInterface) (qp : Qp) (st : HardStateM)
    (d : WalDur) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (h : WalH GF) (rt : w64), ⌜h.toWalA = a ∧ h.γ = γs ∧ h.w = w ∧ st = catchUpHS σ.hs i t rt ∧ rt ≠ W64 0⌝ ∗
    □ srvRtCert cl i rt ∗ walHistH h (walSrvHist d.H ++ [WalOpG.save st []]) true ∗
    Qa (walSrvHist d.H ++ [WalOpG.save st []]) ∗ catchUpRest a X γw γk γhw γhw2 γnm γds tok o md h ∗
    walHdlQ γhw2 ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ WalFs.walAreaRes a.jr ∗
    ((⌜walSrvHist d.H = walRestartHist o.Hs ∧ catchUpInLogσ σ (uint.nat i) t⌝ ∗
        WalFs.walLenLb w a.dir γs.inc 0 ∗ catchUpBk D be ∗ ⌜∃ cs : ConfStateM, v3ConfStateIs D cs⌝) ∨
      (∃ (cs : ConfStateM) (al : Bool),
        ⌜walSrvHist d.H = walRestartHist o.Hs ++ [WalOpG.snap (catchUpMeta cs i t) al] ∧
          ¬ catchUpInLogσ σ (uint.nat i) t ∧ v3ConfStateIs D cs⌝)))

/-- **`SaveSnapshot`'s commit in the store's kit** (`lensA.Qsn`, case (B)): code's history and `Qa` past the snapshot
record at a conf state of `D`, appended to `walRestartHist o.Hs`, the second record's credit, and the rest. -/
def catchUpQsn (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF)
    (o : WalRPh) (σ : StorContents) (md : WalMeta) (i t : w64) (D : backend.Data)
    (Qa : WalHist → IProp GF) (w : Loc) (γs : WalFs.WalShN) (qp : Qp) (m : SnapshotMetadataM)
    (d : WalDur) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (h : WalH GF) (cs : ConfStateM) (al : Bool),
    ⌜h.toWalA = a ∧ h.γ = γs ∧ h.w = w ∧ m = catchUpMeta cs i t ∧ walSrvHist d.H = walRestartHist o.Hs ∧
      ¬ catchUpInLogσ σ (uint.nat i) t ∧ v3ConfStateIs D cs⌝ ∗
    walHistH h (walSrvHist d.H ++ [WalOpG.snap m al]) true ∗ Qa (walSrvHist d.H ++ [WalOpG.snap m al]) ∗ £ 1 ∗
    catchUpRest a X γw γk γhw γhw2 γnm γds tok o md h ∗
    walHdlQ γhw2 ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ WalFs.walAreaRes a.jr)

/-- **`Close`'s commit in the store's kit** (`lensA.Qcl`, case (B)): the durable records' history is catch-up's
(`catchUpRes`, not `inLog`), with code's history and `Qa` at it, and the rest. -/
def catchUpQcl (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF)
    (o : WalRPh) (σ : StorContents) (md : WalMeta) (cl : Cluster) (i t : w64) (D : backend.Data)
    (Qa : WalHist → IProp GF) (w : Loc) (γs : WalFs.WalShN) (qp : Qp) (d : WalDur) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (h : WalH GF) (rt : w64) (cs : ConfStateM) (al : Bool),
    ⌜h.toWalA = a ∧ h.γ = γs ∧ h.w = w ∧ walSrvHist d.H = (catchUpRes σ o.Hs i t rt cs al).2 ∧
      ¬ catchUpInLogσ σ (uint.nat i) t ∧ rt ≠ W64 0 ∧ v3ConfStateIs D cs⌝ ∗
    □ srvRtCert cl i rt ∗ walHistH h (walSrvHist d.H) true ∗ Qa (walSrvHist d.H) ∗
    catchUpRest a X γw γk γhw γhw2 γnm γds tok o md h ∗
    walHdlQ γhw2 ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ WalFs.walAreaRes a.jr)

/-- **What the reopen gives `hB`** (`lensA.KB`): `lensA.hB`'s result, exactly, at the store's `PostWA`
(`catchUpPostWA`) and `KrB` (`catchUpBk D`). -/
def catchUpKB (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) (o : WalRPh) (σ : StorContents) (md : WalMeta)
    (cl : Cluster) (i t : w64) (D : backend.Data) (Qa : WalHist → IProp GF) (CIf : MetaCI → IProp GF)
    (be : GoInterface) (qp : Qp) (w' hp : Loc) (esl : GoSlice) (sp' mp : Loc) : IProp GF :=
  iprop(∃ (ci ciTerm rt : w64) (σ' : StorContents) (Hs' : WalHist),
      ⌜uint.nat σ.hs.Commit' < uint.nat ci ∧ ciTerm ≠ W64 0 ∧
        (∃ (cs : ConfStateM) (al : Bool), (σ', Hs') = catchUpRes σ o.Hs ci ciTerm rt cs al) ∧
        ∃ d' : WalDur, walFilesFactsC o.ic.1 o.ic.2 σ' Hs' d' ∧ d'.cut = 0 ∧ d'.pur = 0⌝ ∗
      □ CIf (ci, ciTerm) ∗ catchUpPostWA cfg a X γw γk γhw γhw2 γnm γds tok o σ md cl i t D Qa w' σ' Hs' ∗
      catchUpBk D be ∗
      (∃ co' : Option CSC, snapCCcs sp' ⟨co', some σ'.base.index', some σ'.base.term', []⟩) ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
        WalFs.walAreaRes a.jr)) ∗
      mp ↦ snapshotMetadata.mk o.ic.1 o.ic.2 ∗
      ∃ (σr : StorContents) (esL' : List Loc), walSrvP.hsIn hp σr.hs ∗ esl ↦*□ esL' ∗
        WalFs.walEntsIn walSrvP esL' σr.ents ∗ ⌜σr.hs = σ'.hs ∧ σr.ents.map walEntUnwrap = σ'.ents⌝)

/-- (`lensA.hA` in the store's instance) **Case (A)'s result**: the read's fact `CIf` pins the read to `(i, t)`, so
`inLog` holds of the read and refutes `Qsv`'s case (B) arm; the history past `Save(st, nil)` is `catchUpRes`'s, and
the first open's handle with code's history there is `catchUpPostWA`'s case (A) arm. -/
theorem catchUpStore_hA [inj : go.BasicIntoValInj] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) (o : WalRPh)
    (σ : StorContents) (md : WalMeta) (cl : Cluster) (i t : w64) (D : backend.Data) (Qa : WalHist → IProp GF)
    (CIf : MetaCI → IProp GF) (hCI : ∀ m, CIf m ⊢ ⌜m = (i, t)⌝)
    (hHf : ∃ d, walFilesFactsC o.ic.1 o.ic.2 σ o.Hs d) (hrf : walReadFacts σ) (hσ : walRead o.Hs = some σ)
    (hi : uint.nat i ≤ 2 ^ 61 - 1) (hdir : a.dir = cfg.DedicatedWALDir')
    (w : Loc) (γs : WalFs.WalShN) (bw : bootstrappedWAL) (be : GoInterface) (so : Option SnapC)
    (ents : List EntryM) (ci ciTerm rt : w64) (qp : Qp) (d : WalDur)
    (hw : bw.w' = w) (hc : uint.nat σ.hs.Commit' < uint.nat ci)
    (hp : snapPairOf (so.map SnapC.model) = basePair σ) (he : ents.map walEntUnwrap = σ.ents)
    (hin : catchUpInLog so ents ci ciTerm) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; letI := inj
    □ CIf (ci, ciTerm) ∗
      catchUpQsv a X γw γk γhw γhw2 γnm γds tok o σ md cl i t D Qa w γs be qp (catchUpHS σ.hs ci ciTerm rt) d ∗
      catchUpShare bw.w' a inj γs ∗
      WalFs.walLenLb bw.w' a.dir γs.inc (d.H.length + 1) ∗ WalFs.walSyncedLb a.dir γs.inc (d.H.length + 1) ⊢
    |={⊤}=> ∃ (σ' : StorContents) (Hs' : WalHist),
      ⌜(∃ (cs : ConfStateM) (al : Bool), (σ', Hs') = catchUpRes σ o.Hs ci ciTerm rt cs al) ∧
        ∃ d' : WalDur, walFilesFactsC o.ic.1 o.ic.2 σ' Hs' d' ∧ d'.cut = 0 ∧ d'.pur = 0⌝ ∗
      catchUpPostWA cfg a X γw γk γhw γhw2 γnm γds tok o σ md cl i t D Qa w σ' Hs' ∗ catchUpBk D be ∗
      (Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
        WalFs.walAreaRes a.jr)) := by
  iintro ⟨#HCI, HQ, Hsh, #-, #Hsy⟩
  ihave %hm := hCI (ci, ciTerm) $$ HCI
  obtain ⟨hci, hct⟩ := Prod.mk.inj hm
  subst hci hct
  have hidx := catchUp_entsIdx hrf hp he
  have hinσ := catchUpInLog_σ hp he hidx hin
  obtain ⟨d0, hf0⟩ := hHf
  have hm0 : walCommitMono o.Hs := hf0.2.2.2.1
  have hc' : σ.commit < uint.nat ci := hc
  iunfold catchUpQsv at HQ
  icases HQ with ⟨%h, %rt', %hq, #Hrc, HH, HQa, HR, Hq2, Hpath, Hres, Harm⟩
  obtain ⟨ha, hγ, hhw, hst, hrt⟩ := hq
  icases Harm with (⟨%hA, #Hl0, Hbk, %hcs⟩ | ⟨%cs, %al, %hB⟩)
  rotate_left
  · iexfalso; ipureintro; exact hB.2.1 hinσ
  obtain ⟨hHd, -⟩ := hA
  obtain ⟨cs, hcs⟩ := hcs
  subst ha hγ hw
  iunfold catchUpRest at HR
  icases HR with ⟨#HS, %hpr, Hst, Hg, Hp2, Hk, Hkp⟩
  obtain ⟨hinc, hmd, hmd'⟩ := hpr
  ihave ⟨HH, %hdf⟩ := walHistH_facts h _ true $$ HH
  obtain ⟨d', hd1, hd2, hd3, hd4, hd5, hd6⟩ := hdf
  have hres : catchUpRes σ o.Hs ci ciTerm rt cs false = ({ σ with hs := catchUpHS σ.hs ci ciTerm rt },
      walRestartHist o.Hs ++ [WalOpG.save (catchUpHS σ.hs ci ciTerm rt) []]) := by
    unfold catchUpRes; simp only [hinσ, ↓reduceIte]
  have hres' : catchUpRes σ o.Hs ci ciTerm rt' cs false = catchUpRes σ o.Hs ci ciTerm rt cs false := by
    unfold catchUpRes; simp only [hinσ, ↓reduceIte]; rw [← hst]
  have hF := catchUp_filesFactsC (cs := cs) (al := false) (rt := rt) (t := ciTerm) (d' := d') hf0 hrf hc' hi
    (by rw [hd4, hres, hHd]) (hd1.trans (hmd.trans (hmd'.trans hf0.2.2.2.2.2.1.symm)))
    (hd2.trans hf0.2.2.2.2.2.2.1.symm) (hd3 rfl)
  have hR := catchUpRes_read (cs := cs) (al := false) (rt := rt) (t := ciTerm) hσ hm0 hc'
  have hRF := (catchUpRes_facts (Hs := o.Hs) (cs := cs) (al := false) (rt := rt) (t := ciTerm) hrf hc' hi).1
  have hRH := catchUpRes_restartHist (cs := cs) (al := false) (rt := rt) (t := ciTerm) hσ hc'
  obtain ⟨σ', Hs', hpair⟩ : ∃ σ' Hs', catchUpRes σ o.Hs ci ciTerm rt cs false = (σ', Hs') := ⟨_, _, rfl⟩
  rw [hpair] at hF hR hRF hRH
  simp only at hF hR hRF hRH
  have hHs' : Hs' = walSrvHist d.H ++ [WalOpG.save (catchUpHS σ.hs ci ciTerm rt) []] := by
    have := (Prod.mk.inj (hpair.symm.trans hres)).2
    rw [this, hHd]
  subst hHs'
  have hlen' : (walRestartHist (walSrvHist d.H ++ [WalOpG.save (catchUpHS σ.hs ci ciTerm rt) []])).length =
      d.H.length + 1 := by
    rw [hRH, List.length_append, walSrvHist_length]; rfl
  iunfold catchUpShare at Hsh
  icases Hsh with ⟨Hws, Hpw, #Hao, Hcp⟩
  imodintro
  iexists σ', _
  iframe Hbk Hcp Hpath Hres
  isplitr
  · ipureintro
    exact ⟨⟨cs, false, hpair.symm⟩, d', hF, hd5, hd6⟩
  iunfold catchUpPostWA
  iright
  iexists rt', cs, false
  isplitr
  · ipureintro; exact ⟨hrt, hcs, by rw [hres', hpair]⟩
  iframe Hrc HQa
  ileft
  iframe Hq2
  iunfold bootWalPostG
  iexists h
  isplitr
  · ipureintro; rfl
  isplitl [Hws Hpw]
  · iapply (wal.restartOkL_share cfg o.ic.1 o.ic.2 _ h _ _).2
    unfold storage.walOpen walPurgeRight walMetaIs
    rw [hhw, hlen']
    iframe Hws Hpw Hao Hl0 Hsy
    ipureintro
    exact ⟨rfl, hR, hmd.trans hmd', hdir, hRF⟩
  · iapply (walRestartPostRA_rest h.toWalA X γw γk γhw γhw2 γnm γds tok o _ md h).2
    iunfold catchUpRest
    iframe HS Hst Hg Hp2 Hk Hkp HH
    ipureintro; exact ⟨hinc, hmd, hmd'⟩

/-- **`walOpenPost2` at another configuration with the same WAL directory** (its `wal.restartOkL` names the
configuration only through `h.dir = cfg.DedicatedWALDir'`). -/
theorem walOpenPost2_cfg (cfg cfg' : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF)
    (X : WalAbs → IProp GF) (γw γhw γhw2 : GName) (tok : IProp GF) (o : WalRPh) (md : WalMeta) (w : Loc)
    (hd' : a.dir = cfg'.DedicatedWALDir') :
    walOpenPost2 cfg a X γw γhw γhw2 tok o md w ⊢ walOpenPost2 cfg' a X γw γhw γhw2 tok o md w := by
  unfold walOpenPost2
  iintro ⟨%h, %σ, Hsh, %hp, Hst, Hg, HH, Hk, Hok⟩
  ihave Hok := (wal.restartOkL_share cfg o.ic.1 o.ic.2 w h σ o.Hs).1 $$ Hok
  icases Hok with ⟨Ho, Hpr, %hw, %hr, Hm, %-, Hsy, %hf⟩
  iexists h, σ
  iframe Hsh Hst Hg HH Hk
  isplitr
  · ipureintro; exact hp
  iapply (wal.restartOkL_share cfg' o.ic.1 o.ic.2 w h σ o.Hs).2
  iframe Ho Hpr Hm Hsy
  ipureintro
  exact ⟨hw, hr, by rw [← hd', ← hp.1], hf⟩

/-- (the kit's `reopenK` in the store's instance; case (B), bootstrap.go:812-817) **Catch-up's reopen**: from `Close`'s
commit (`catchUpQcl`: code's history at catch-up's, synced to its end, the first open's result), the files `Close`
left are the kept files at the closed phase `o.closedAt` (`walHistH_disk`, `catchUp_filesFactsC`); the store moves
there (`walStoreR_closeMove`) and lends them (`walStoreR_lentRe`) to `openWALFromSnapshot.wp_filesLentGcs`, whose
handle step is `walStoreR_reopenStep`; its result, with the backend's resources back, is `catchUpKB`. -/
theorem catchUpStore_reopen (hStep : bootstrap.walHandleStepK.law (GF := GF) (hG := hG))
    (hC : bootRestartG.callees (GF := GF) (hG := hG)) [inj : go.BasicIntoValInj]
    (cfgS cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) [Timeless tok] (o : WalRPh)
    (σ : StorContents) (md : WalMeta) (cl : Cluster) (i t : w64) (D : backend.Data) (Qa : WalHist → IProp GF)
    (CIf : MetaCI → IProp GF)
    (hHf : ∃ d, walFilesFactsC o.ic.1 o.ic.2 σ o.Hs d) (hrf : walReadFacts σ) (hσ : walRead o.Hs = some σ)
    (hi : uint.nat i ≤ 2 ^ 61 - 1) (hc : uint.nat σ.hs.Commit' < uint.nat i) (ht : t ≠ W64 0)
    (hdirS : a.dir = cfgS.DedicatedWALDir') (hnf : cfg.UnsafeNoFsync' = false) (hdir : a.dir = cfg.DedicatedWALDir')
    (hAF : walAreaFacts a) (hdne : a.dir ≠ [])
    (hX2 : ∀ (Hs2 : WalHist) (c2 : StorContents) (H2 : List StorContents),
      (∃ (rt : w64) (cs : ConfStateM) (al : Bool), Hs2 = (catchUpRes σ o.Hs i t rt cs al).2) →
      ¬ catchUpInLogσ σ (uint.nat i) t → c2 :: H2 = walReadsOf Hs2 →
      X o.drop.w ⊢ X (o.closedAt md Hs2 c2 H2).w)
    (be : GoInterface) (kb : mvcc.KBReal) (Wb Pk : IProp GF) (bk : GMap GoString backend.BktData)
    (hbk : be = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #kb.be ∧
      membership.membersDecode bk ∧ (membership.membersOfBk bk).1 ≠ ∅ ∧ kb.P.has mvcc.membersBI ∧
      kb.P.has mvcc.membersRemovedBI ∧ (D.lookup go!"members").getD ∅ = (bk.lookup go!"members").getD ∅)
    (w : Loc) (γs : WalFs.WalShN) (qp : Qp) (sp : Loc) (c : CSC) (d3 : WalDur) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; letI := inj
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ walAreaInv a ∗
      zapLoggerOk cfg.Logger' ∗ □ CIf (i, t) ∗ backend.isBackend kb.γB kb.P Wb Pk kb.be ∗
      backend.rbNoClaim kb.γB kb.P membership.memberBkts ∗
      snapCCcs sp ⟨some c, some i, some t, []⟩ ∗
      catchUpQcl a X γw γk γhw γhw2 γnm γds tok o σ md cl i t D Qa w γs qp d3 ∗
      WalFs.walSyncedLb a.dir γs.inc d3.H.length ∗ WalFs.walUnlockedTok ∗
      Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ∗ Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗
      WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗
      backend.bkRPool kb.γB kb.P kb.be ∗ threadTok ∗ backend.rbOwnIn kb.γB membership.memberBkts bk ⊢
    WP (App (App (Val (@! openWALFromSnapshot)) (Val #cfg)) (Val #sp))
      {{ v, ∃ (w' hp : Loc) (esl : GoSlice) (sp' mp : Loc),
          ⌜v = PairV (PairV (PairV (PairV #w' #hp) #esl) #sp') #mp⌝ ∗
          catchUpKB cfgS a X γw γk γhw γhw2 γnm γds tok o σ md cl i t D Qa CIf be qp w' hp esl sp' mp }}) := by
  obtain ⟨d0, hf0⟩ := hHf
  have hm0 : walCommitMono o.Hs := hf0.2.2.2.1
  have hc' : σ.commit < uint.nat i := hc
  obtain ⟨hia, hca, hpf⟩ := hAF
  iintro ⟨#Hpk, #Hai, #Hzap, #HCI, #HisB, #HnoC, Hsnap, HQ, #Hsy3, Hunl, Hcpd, Hcpr, #Hao, Hpool, Htt, Hown⟩
  iunfold catchUpQcl at HQ
  icases HQ with ⟨%h, %rt, %cs, %al, %hq, #Hrc, HH, HQa, HR, Hq2, Hpath, Hres⟩
  obtain ⟨ha, hγ, -, hH3, hnin, hrt, hcs⟩ := hq
  subst ha hγ
  iunfold catchUpRest at HR
  icases HR with ⟨#HS, %hpr, #Hst, Hg, Hp2, Hk, Hkp⟩
  obtain ⟨hinc, hmd, hmd'⟩ := hpr
  have hR := catchUpRes_read (cs := cs) (al := al) (rt := rt) (t := t) hσ hm0 hc'
  have hRF := (catchUpRes_facts (Hs := o.Hs) (cs := cs) (al := al) (rt := rt) (t := t) hrf hc' hi).1
  have hRH := catchUpRes_restartHist (cs := cs) (al := al) (rt := rt) (t := t) hσ hc'
  have hne := catchUpRes_snd_ne σ o.Hs i t rt cs al
  have hB := catchUpRes_B (Hs := o.Hs) (rt := rt) (cs := cs) (al := al) hnin
  obtain ⟨σ2, Hs2, hpair⟩ : ∃ σ2 Hs2, catchUpRes σ o.Hs i t rt cs al = (σ2, Hs2) := ⟨_, _, rfl⟩
  have hσ2 : σ2.base = entryID.mk t i := by
    have := congrArg Prod.fst (hpair.symm.trans hB); simp only at this; rw [this]
  have hX2' := hX2 Hs2
  rw [hpair] at hR hRF hRH hne hH3
  simp only at hR hRF hRH hne hH3
  have hHs2 : Hs2 = (catchUpRes σ o.Hs i t rt cs al).2 := by rw [hpair]
  ihave HQa : Qa Hs2 $$ [HQa]
  · rw [← hH3]; iexact HQa
  -- the files `Close` left
  ihave Hdisk := walHistH_disk h _ true $$ HH
  icases Hdisk with ⟨%d, Hd, #Hn, %hdf⟩
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := hdf
  have hF := catchUp_filesFactsC (cs := cs) (al := al) (rt := rt) (t := t) (ci := i) (d' := d) hf0 hrf hc' hi
    (by rw [hd4, hH3, hpair]) (hd1.trans (hmd.trans (hmd'.trans hf0.2.2.2.2.2.1.symm)))
    (hd2.trans hf0.2.2.2.2.2.2.1.symm) (hd3 rfl)
  rw [hpair] at hF
  simp only at hF
  have hlen3 : d3.H.length = Hs2.length := by rw [← walSrvHist_length, hH3]
  obtain ⟨c2, H2, hr2⟩ : ∃ c2 H2, c2 :: H2 = walReadsOf Hs2 := by
    cases hrs : walReadsOf Hs2 with
    | nil =>
      have := walReadsOf_length Hs2
      rw [hrs] at this
      exact absurd (List.eq_nil_of_length_eq_zero this.symm) hne
    | cons c2 H2 => exact ⟨c2, H2, rfl⟩
  ihave HK : walFilesK h.toWalA o.ic.1 o.ic.2 o.iw σ2 Hs2 false $$ [Hd]
  · unfold walFilesK
    iexists d
    rw [← hinc, ← hlen3]
    iframe Hd Hn Hsy3
    ipureintro
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hF, hd5, hd6⟩
  have hb : snapPairOf (Option.map SnapC.model
      (some (⟨none, some ⟨some c, some i, some t, []⟩, []⟩ : SnapC))) = basePair σ2 := by
    unfold basePair; rw [hσ2]; rfl
  iapply (wp_ncfupd _ _ (by rfl))
  iintro Hnc
  imod (walStoreR_closeMove h.toWalA X γw γk γhw γhw2 γnm γds tok h rfl o md σ2 Hs2 c2 H2 ⟨hmd, hmd'⟩ hr2
      (hX2 Hs2 c2 H2 ⟨rt, cs, al, hHs2⟩ hnin hr2) ⊤ CoPset.subseteq_top)
    $$ [Hnc Hg Hk Hp2 Hq2 HK] with ⟨Hnc, Hw⟩
  · iframe Hst Hnc HS Hg Hk Hp2 Hq2 HK
  imodintro
  iframe Hnc
  wp_apply (openWALFromSnapshot.wp_filesLentGcs hC.hWALDir hC.hFatal hC.hInfo hC.hErr hC.hGI hC.hGT hC.hOpen
      hC.hReadAll hC.hWClose hC.hRepair hC.hRepairH hC.hDrop hC.hUnm walStoreN
      (fun o2 => iprop(walRWQ2 γw γk γhw γhw2 h o2 ∗ srvWalKeep h)) (walClosedRowsH h X) (fun _ => iprop(True))
      iprop(walStore (L := hG.goose_localGS) walStoreN γw
        (fun w => iprop(walRepR h.toWalA γk γhw γhw2 γnm γds w ∗ X w)) tok ∗ walAreaInv h.toWalA)
      h.toWalA o.ic.1 o.ic.2 o.iw σ2 Hs2 (o.closedAt md Hs2 c2 H2) (o.closedAt md Hs2 c2 H2)
      (walOpenPost2 cfg h.toWalA X γw γhw γhw2 tok (o.closedAt md Hs2 c2 H2) md) True
      (by
        iintro ⟨#Hs, -⟩
        iapply (srvFilesLent_frameW walStoreN (walRWQ2 γw γk γhw γhw2 h) (walClosedRowsH h X)
          (fun _ => iprop(True)) (srvWalKeep h))
        iapply (walStoreR_lentRe h.toWalA X γw γk γhw γhw2 γnm γds tok h rfl)
        iexact Hs)
      (walTornTrue_of _ h.toWalA o.iw)
      (walClosedRowsH_unlF h X h.toWalA rfl (o.closedAt md Hs2 c2 H2) md c2 H2 Hs2.length rfl σ2 rfl hR)
      trivial
      (walClosedRowsH_drop0 h X h.toWalA rfl (o.closedAt md Hs2 c2 H2) md c2 H2 Hs2.length rfl rfl hRH)
      (by iintro Hp; iexact Hp)
      (fun w' qp' _ => by
        rw [hRH]
        iintro ⟨HSl, HW, Hnc, Hwf, Hpur, Hsy, Hlen, Hao, Hcp, Hpath, Hres⟩
        icases HW with ⟨Hw, Hkp⟩
        iapply (walStoreR_reopenStep hStep cfg h.toWalA X γw γk γhw γhw2 γnm γds tok h rfl
          (o.closedAt md Hs2 c2 H2) σ2 md c2 H2 Hs2.length rfl rfl hR hRF hRH hdir w' qp')
        iframe HSl Hw Hkp Hnc Hwf Hpur Hsy Hlen Hao Hcp Hpath Hres)
      cfg sp ⟨some c, some i, some t, []⟩ qp walStoreN_sub_walAuMask hnf hdir hdne hia hca hpf)
    $$ [Hsnap Hunl Hcpd Hw Hkp Hpath Hres Hcpr]
    as %w' %hp %esl %sp' %mp ⟨%hsp, Hsnap, Hfr, Hmp, %σr, %esL, Hhs, Hesl, Hents, %hrd, Hpost⟩
  · iframe Hzap Hsnap
    isplitl [Hunl Hcpd]
    · unfold walFilesH; iframe Hunl Hcpd
    isplitr
    · iintro !>; ileft; ipureintro; intro dd hdd; rw [← walClosed_newestPair hdd, hb]
    isplitl [Hw Hkp]
    · iframe Hw Hkp
    iframe Hst Hai
    unfold walAreaHeld
    iframe Hao Hpath Hres Hcpr
    ipureintro; exact ⟨hia, hca, hpf⟩
  obtain ⟨dd, hdd, hrdall⟩ := hrd
  have hrr := walReopenRead_eq hdd.1 hrdall
  iexists w', hp, esl, sp', mp
  isplitr
  · ipureintro; rfl
  iunfold catchUpKB
  iexists i, t, rt, σ2, Hs2
  isplitr
  · ipureintro; exact ⟨hc, ht, ⟨cs, al, hpair.symm⟩, dd, hdd⟩
  iframe HCI Hfr Hmp
  isplitl [HQa Hpost]
  · iunfold catchUpPostWA
    iright
    iexists rt, cs, al
    isplitr
    · ipureintro; exact ⟨hrt, hcs, hpair.symm⟩
    iframe Hrc HQa
    iright
    iexists c2, H2
    isplitr
    · ipureintro; exact hr2
    iapply (walOpenPost2_cfg cfg cfgS h.toWalA X γw γhw γhw2 tok _ md w' hdirS)
    iexact Hpost
  isplitl [Hpool Htt Hown]
  · iunfold catchUpBk
    iexists kb, Wb, Pk, bk
    iframe HisB Hpool Htt HnoC Hown
    ipureintro; exact hbk
  isplitl [Hsnap]
  · iexists (some c)
    subst hsp
    rw [hσ2]
    iexact Hsnap
  iexists σr, esL
  iframe Hesl Hents
  isplitl [Hhs]
  · rw [show (walSrvP (GF := GF)).hsIn = walHsIn from rfl]; iexact Hhs
  ipureintro; exact hrr

end lens

end Robust
end EtcdGrove
end Perennial
