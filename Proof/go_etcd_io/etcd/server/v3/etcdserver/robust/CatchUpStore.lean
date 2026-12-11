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

/-- The two filters of a list by a predicate and its negation partition it. -/
theorem length_filter_not_add {α : Type} (p : α → Bool) (l : List α) :
    (l.filter (fun k => !p k)).length + (l.filter p).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases hx : p x <;> simp [hx] <;> omega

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
    ghostVar γw (1 : Qp).half o.drop.w ∗ walHdlP γhw2 ∗ ghostVar γk (1 : Qp).half (o.iw, o.Hs, true, o.ic))

theorem walRestartPostRA_rest (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds : GName)
    (tok : IProp GF) (Qa : WalH GF → WalHist → IProp GF) (o : WalRPh) (Hh : WalHist) (md : WalMeta) (h : WalH GF) :
    walRestartPostRA a X γw γk γhw γhw2 γnm γds tok Qa o Hh md h ⊣⊢
      catchUpRest a X γw γk γhw γhw2 γnm γds tok o md h ∗ Qa h Hh ∗ walHSyncedLb h Hh.length := by
  unfold walRestartPostRA catchUpRest
  constructor
  · iintro ⟨HS, Hp, Hst, Hg, Hp2, Hk, HH, Hkp⟩
    iframe HS Hp Hst Hg Hp2 Hk HH Hkp
  · iintro ⟨⟨HS, Hp, Hst, Hg, Hp2, Hk⟩, HH, Hkp⟩
    iframe HS Hp Hst Hg Hp2 Hk HH Hkp

/-- **The area's frame** (the path share and the area's resources), as one resource. -/
def catchUpFrame (a : WalA GF) (qp : Qp) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ WalFs.walAreaRes a.jr)

/-- **`Save(st, nil)`'s commit in the store's kit** (`lensA.Qsv`): code's history `walHistH` and the caller's state
`Qa` past the record, the raft term `rt` the record carries (certified), the rest of the first open's result, the
slot's quarter of `γhw2` and the area's frame; then case (A)'s arm (the record appended to `walRestartHist o.Hs`, the
read `inLog`: the handle's length bound, the backend's resources and a conf state of `D` for `hA`) or case (B)'s (the
record after the snapshot record, not `inLog`). -/
def catchUpQsv (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF)
    (o : WalRPh) (σ : StorContents) (md : WalMeta) (cl : Cluster) (i t : w64) (D : backend.Data)
    (kb : mvcc.KBReal) (Wb Pk : IProp GF) (bk : GMap GoString backend.BktData)
    (Qa : WalH GF → WalHist → IProp GF) (w : Loc) (γs : WalFs.WalShN) (be : GoInterface) (qp : Qp) (st : HardStateM)
    (d : WalDur) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (h : WalH GF) (rt : w64), ⌜h.toWalA = a ∧ h.γ = γs ∧ h.w = w ∧ st = catchUpHS σ.hs i t rt ∧ rt ≠ W64 0⌝ ∗
    □ srvRtCert cl i rt ∗ ⌜walHistFacts h (walSrvHist d.H ++ [WalOpG.save st []])⌝ ∗
    Qa h (walSrvHist d.H ++ [WalOpG.save st []]) ∗ catchUpRest a X γw γk γhw γhw2 γnm γds tok o md h ∗
    £ 2 ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ WalFs.walAreaRes a.jr ∗
    ((⌜walSrvHist d.H = walRestartHist o.Hs ∧ catchUpInLogσ σ (uint.nat i) t⌝ ∗
        WalFs.walLenLb w a.dir γs.inc 0 ∗ catchUpBkAt D kb Wb Pk bk be ∗ ⌜∃ cs : ConfStateM, v3ConfStateIs D cs⌝) ∨
      (∃ (cs : ConfStateM) (al : Bool),
        ⌜walSrvHist d.H = walRestartHist o.Hs ++ [WalOpG.snap (catchUpMeta cs i t) al] ∧
          ¬ catchUpInLogσ σ (uint.nat i) t ∧ v3ConfStateIs D cs⌝)))

/-- **`SaveSnapshot`'s commit in the store's kit** (`lensA.Qsn`, case (B)): code's history and `Qa` past the snapshot
record at a conf state of `D`, appended to `walRestartHist o.Hs`, the second record's credit, and the rest. -/
def catchUpQsn (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF)
    (o : WalRPh) (σ : StorContents) (md : WalMeta) (i t : w64) (D : backend.Data)
    (Qa : WalH GF → WalHist → IProp GF) (w : Loc) (γs : WalFs.WalShN) (qp : Qp) (m : SnapshotMetadataM)
    (d : WalDur) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (h : WalH GF) (cs : ConfStateM) (al : Bool),
    ⌜h.toWalA = a ∧ h.γ = γs ∧ h.w = w ∧ m = catchUpMeta cs i t ∧ walSrvHist d.H = walRestartHist o.Hs ∧
      ¬ catchUpInLogσ σ (uint.nat i) t ∧ v3ConfStateIs D cs⌝ ∗
    Qa h (walSrvHist d.H ++ [WalOpG.snap m al]) ∗ £ 2 ∗
    catchUpRest a X γw γk γhw γhw2 γnm γds tok o md h ∗
    Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ WalFs.walAreaRes a.jr)

/-- **`Close`'s commit in the store's kit** (`lensA.Qcl`, case (B)): the durable records' history is catch-up's
(`catchUpRes`, not `inLog`), with code's history and `Qa` at it, and the rest. -/
def catchUpQcl (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF)
    (o : WalRPh) (σ : StorContents) (md : WalMeta) (cl : Cluster) (i t : w64) (D : backend.Data)
    (Qa : WalH GF → WalHist → IProp GF) (w : Loc) (γs : WalFs.WalShN) (qp : Qp) (d : WalDur) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (h : WalH GF) (rt : w64) (cs : ConfStateM) (al : Bool),
    ⌜h.toWalA = a ∧ h.γ = γs ∧ h.w = w ∧ walSrvHist d.H = (catchUpRes σ o.Hs i t rt cs al).2 ∧
      ¬ catchUpInLogσ σ (uint.nat i) t ∧ rt ≠ W64 0 ∧ v3ConfStateIs D cs⌝ ∗
    □ srvRtCert cl i rt ∗ Qa h (walSrvHist d.H) ∗ £ 2 ∗
    catchUpRest a X γw γk γhw γhw2 γnm γds tok o md h ∗
    Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ WalFs.walAreaRes a.jr)

/-- **What the reopen gives `hB`** (`lensA.KB`): `lensA.hB`'s result, exactly, at the store's `PostWA`
(`catchUpPostWA`) and `KrB` (`catchUpBkAt D kb Wb Pk bk`). -/
def catchUpKB (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) (o : WalRPh) (σ : StorContents) (md : WalMeta)
    (cl : Cluster) (i t : w64) (D : backend.Data)
    (kb : mvcc.KBReal) (Wb Pk : IProp GF) (bk : GMap GoString backend.BktData) (Qa : WalH GF → WalHist → IProp GF)
    (CIf : MetaCI → IProp GF)
    (be : GoInterface) (qp : Qp) (w' hp : Loc) (esl : GoSlice) (sp' mp : Loc) : IProp GF :=
  iprop(∃ (ci ciTerm rt : w64) (σ' : StorContents) (Hs' : WalHist),
      ⌜uint.nat σ.hs.Commit' < uint.nat ci ∧ ciTerm ≠ W64 0 ∧
        (∃ (cs : ConfStateM) (al : Bool), (σ', Hs') = catchUpRes σ o.Hs ci ciTerm rt cs al) ∧
        ∃ d' : WalDur, walFilesFactsC o.ic.1 o.ic.2 σ' Hs' d' ∧ d'.cut = 0 ∧ d'.pur = 0⌝ ∗
      □ CIf (ci, ciTerm) ∗ catchUpPostWA cfg a X γw γk γhw γhw2 γnm γds tok o σ md cl i t D Qa w' σ' Hs' ∗
      catchUpBkAt D kb Wb Pk bk be ∗
      (∃ co' : Option CSC, snapCCcs sp' ⟨co', some σ'.base.index', some σ'.base.term', []⟩) ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
        WalFs.walAreaRes a.jr)) ∗
      mp ↦ snapshotMetadata.mk o.ic.1 o.ic.2 ∗
      ∃ (σr : StorContents) (esL' : List Loc), walSrvP.hsIn hp σr.hs ∗ esl ↦*□ esL' ∗
        WalFs.walEntsIn walSrvP esL' σr.ents ∗ ⌜σr.hs = σ'.hs ∧ σr.ents.map walEntUnwrap = σ'.ents ∧
          -- (P18-1, coordinator-E #84 7605097202) the entries well-formed and sized (`walEntsIn_entRZ`'s)
          ∀ e ∈ σr.ents, ∃ c : EntryC, e = walEntW c ∧ ufWire entrySchema c.uf ∧ entSizeOk c⌝)

/-- (`lensA.hA` in the store's instance) **Case (A)'s result**: the read's fact `CIf` pins the read to `(i, t)`, so
`inLog` holds of the read and refutes `Qsv`'s case (B) arm; the history past `Save(st, nil)` is `catchUpRes`'s, and
the first open's handle with code's history there is `catchUpPostWA`'s case (A) arm. -/
theorem catchUpStore_hA [inj : go.BasicIntoValInj] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) (o : WalRPh)
    (σ : StorContents) (md : WalMeta) (cl : Cluster) (i t : w64) (D : backend.Data)
    (kb : mvcc.KBReal) (Wb Pk : IProp GF) (bk : GMap GoString backend.BktData) (Qa : WalH GF → WalHist → IProp GF)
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
      catchUpQsv a X γw γk γhw γhw2 γnm γds tok o σ md cl i t D kb Wb Pk bk Qa w γs be qp
        (catchUpHS σ.hs ci ciTerm rt) d ∗
      catchUpShare bw.w' a inj γs ∗
      WalFs.walLenLb bw.w' a.dir γs.inc (d.H.length + 1) ∗ WalFs.walSyncedLb a.dir γs.inc (d.H.length + 1) ⊢
    |={⊤}=> ∃ (σ' : StorContents) (Hs' : WalHist),
      ⌜(∃ (cs : ConfStateM) (al : Bool), (σ', Hs') = catchUpRes σ o.Hs ci ciTerm rt cs al) ∧
        ∃ d' : WalDur, walFilesFactsC o.ic.1 o.ic.2 σ' Hs' d' ∧ d'.cut = 0 ∧ d'.pur = 0⌝ ∗
      catchUpPostWA cfg a X γw γk γhw γhw2 γnm γds tok o σ md cl i t D Qa w σ' Hs' ∗ catchUpBkAt D kb Wb Pk bk be ∗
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
  icases HQ with ⟨%h, %rt', %hq, #Hrc, %hdf, HQa, HR, -, Hpath, Hres, Harm⟩
  obtain ⟨ha, hγ, hhw, hst, hrt⟩ := hq
  icases Harm with (⟨%hA, #Hl0, Hbk, %hcs⟩ | ⟨%cs, %al, %hB⟩)
  rotate_left
  · iexfalso; ipureintro; exact hB.2.1 hinσ
  obtain ⟨hHd, -⟩ := hA
  obtain ⟨cs, hcs⟩ := hcs
  subst ha hγ hw
  iunfold catchUpRest at HR
  icases HR with ⟨#HS, %hpr, Hst, Hg, Hp2, Hk⟩
  obtain ⟨hinc, hmd, hmd'⟩ := hpr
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
  iframe Hrc
  ileft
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
  · iapply (walRestartPostRA_rest h.toWalA X γw γk γhw γhw2 γnm γds tok Qa o _ md h).2
    iunfold catchUpRest
    iframe HS Hst Hg Hp2 Hk HQa
    isplitr
    · ipureintro; exact ⟨hinc, hmd, hmd'⟩
    unfold walHSyncedLb
    rw [List.length_append, walSrvHist_length]
    iexact Hsy

/-- **`walOpenPost2` at another configuration with the same WAL directory** (its `wal.restartOkL` names the
configuration only through `h.dir = cfg.DedicatedWALDir'`). -/
theorem walOpenPost2_cfg (cfg cfg' : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF)
    (X : WalAbs → IProp GF) (γw γhw γhw2 : GName) (tok : IProp GF) (Qa : WalH GF → WalHist → IProp GF) (o : WalRPh)
    (md : WalMeta) (w : Loc) (hd' : a.dir = cfg'.DedicatedWALDir') :
    walOpenPost2 cfg a X γw γhw γhw2 tok Qa o md w ⊢ walOpenPost2 cfg' a X γw γhw γhw2 tok Qa o md w := by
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
    (σ : StorContents) (md : WalMeta) (cl : Cluster) (i t : w64) (D : backend.Data) (Qa : WalH GF → WalHist → IProp GF)
    (CIf : MetaCI → IProp GF) (Ns : Namespace) (Pc : IProp GF) (Pshut : WalHist → IProp GF)
    (hNs : (↑walStoreN : CoPset) ⊆ ⊤ \ ↑Ns)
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
      walHistLaws Ns a γhw γhw2 o.Hs cl σ i t D Pc Pshut Qa ∗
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
          catchUpKB cfgS a X γw γk γhw γhw2 γnm γds tok o σ md cl i t D kb Wb Pk bk Qa CIf be qp
            w' hp esl sp' mp }}) := by
  obtain ⟨d0, hf0⟩ := hHf
  have hm0 : walCommitMono o.Hs := hf0.2.2.2.1
  have hc' : σ.commit < uint.nat i := hc
  obtain ⟨hia, hca, hpf⟩ := hAF
  iintro ⟨#Hpk, #Hai, #HL, #Hzap, #HCI, #HisB, #HnoC, Hsnap, HQ, #Hsy3, Hunl, Hcpd, Hcpr, #Hao, Hpool, Htt, Hown⟩
  iunfold catchUpQcl at HQ
  icases HQ with ⟨%h, %rt, %cs, %al, %hq, #Hrc, HQa, Hlc, HR, Hpath, Hres⟩
  obtain ⟨ha, hγ, -, hH3, hnin, hrt, hcs⟩ := hq
  subst ha hγ
  iunfold catchUpRest at HR
  icases HR with ⟨#HS, %hpr, #Hst, Hg, Hp2, Hk⟩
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
  ihave HQa : Qa h Hs2 $$ [HQa]
  · rw [← hH3]; iexact HQa
  have hlen3 : d3.H.length = Hs2.length := by rw [← walSrvHist_length, hH3]
  iapply (wp_ncfupd _ _ (by rfl))
  iintro Hnc
  -- (take): code's history out of the holder, to `Pshut`, before the files are lent
  icases Hlc with ⟨Hlc1, Hlc2⟩
  ihave #HL2 := HL
  iunfold walHistLaws at HL2
  icases HL2 with ⟨-, -, -, -, #Htake, -⟩
  ihave #Hsy3' : walHSyncedLb h Hs2.length $$ []
  · unfold walHSyncedLb; rw [← hlen3]; iexact Hsy3
  imod Htake $$ %h %Hs2 %rfl HQa HS Hp2 Hsy3' Hlc1 Hnc with ⟨Hnc, Hp2, HH, HPs⟩
  -- the files `Close` left
  ihave Hdisk := walHistH_disk h _ true $$ HH
  icases Hdisk with ⟨%d, Hd, #Hn, %hdf⟩
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := hdf
  have hF := catchUp_filesFactsC (cs := cs) (al := al) (rt := rt) (t := t) (ci := i) (d' := d) hf0 hrf hc' hi
    (by rw [hd4, hpair]) (hd1.trans (hmd.trans (hmd'.trans hf0.2.2.2.2.2.1.symm)))
    (hd2.trans hf0.2.2.2.2.2.2.1.symm) (hd3 rfl)
  rw [hpair] at hF
  simp only at hF
  have hne2 : walRead Hs2 ≠ some σ := by
    rw [hR]; intro e
    have h1 : σ2.hs.Commit' = i := by
      have hhs : (catchUpRes σ o.Hs i t rt cs al).1.hs = catchUpHS σ.hs i t rt := by
        unfold catchUpRes; split <;> rfl
      rw [show σ2 = (catchUpRes σ o.Hs i t rt cs al).1 from (congrArg Prod.fst hpair).symm, hhs,
        catchUpHS_commit]
    rw [Option.some.inj e] at h1
    have : σ.commit = uint.nat σ.hs.Commit' := rfl
    rw [h1] at this; omega
  have hok2 : walOkFrom Hs2.length Hs2 := by
    intro j h1 h2
    have hj : j = Hs2.length := by omega
    subst hj
    rw [List.take_of_length_le (Nat.le_refl _)]
    exact ⟨by rw [hF.2.1]; rfl, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1⟩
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
  imod (walStoreR_closeMove h.toWalA X γw γk γhw γhw2 γnm γds tok h rfl o md σ2 Hs2 c2 H2 ⟨hmd, hmd'⟩ hr2
      (hX2 Hs2 c2 H2 ⟨rt, cs, al, hHs2⟩ hnin hr2) ⊤ CoPset.subseteq_top)
    $$ [Hnc Hg Hk Hp2 HK] with ⟨Hnc, Hw⟩
  · iframe Hst Hnc HS Hg Hk Hp2 HK
  imodintro
  iframe Hnc
  wp_apply (openWALFromSnapshot.wp_filesLentGcs hC.hWALDir hC.hFatal hC.hInfo hC.hErr hC.hGI hC.hGT hC.hOpen
      hC.hReadAll hC.hWClose hC.hRepair hC.hRepairH hC.hDrop hC.hUnm walStoreN
      (fun o2 => iprop(walRWQ2 γw γk γhw γhw2 h o2 ∗
        iprop(Pshut Hs2 ∗ £ 1 ∗ walHistLaws Ns h.toWalA γhw γhw2 o.Hs cl σ i t D Pc Pshut Qa)))
      (walClosedRowsH h X) (fun _ => iprop(True))
      iprop(walStore (L := hG.goose_localGS) walStoreN γw
        (fun w => iprop(walRepR h.toWalA γk γhw γhw2 γnm γds w ∗ X w)) tok ∗ walAreaInv h.toWalA)
      h.toWalA o.ic.1 o.ic.2 o.iw σ2 Hs2 (o.closedAt md Hs2 c2 H2) (o.closedAt md Hs2 c2 H2)
      (walOpenPost2 cfg h.toWalA X γw γhw γhw2 tok Qa (o.closedAt md Hs2 c2 H2) md) True
      (by
        iintro ⟨#Hs, -⟩
        iapply (srvFilesLent_frameW walStoreN (walRWQ2 γw γk γhw γhw2 h) (walClosedRowsH h X)
          (fun _ => iprop(True)) iprop(Pshut Hs2 ∗ £ 1 ∗ walHistLaws Ns h.toWalA γhw γhw2 o.Hs cl σ i t D Pc Pshut Qa))
        iapply (walStoreR_lentRe h.toWalA X γw γk γhw γhw2 γnm γds tok h rfl)
        iexact Hs)
      (walTornTrue_of _ h.toWalA o.iw)
      (walClosedRowsH_unlF h X h.toWalA rfl (o.closedAt md Hs2 c2 H2) md c2 H2 Hs2.length rfl σ2 rfl hR)
      trivial
      (walClosedRowsH_drop0 h X h.toWalA rfl (o.closedAt md Hs2 c2 H2) md c2 H2 Hs2.length rfl rfl hRH)
      (by iintro Hp; iexact Hp)
      (fun w' qp' _ => by
        rw [hRH]
        have hRH' : walRestartHist (o.closedAt md Hs2 c2 H2).Hs = Hs2 := hRH
        iintro ⟨HSl, HW, Hnc, Hwf, Hpur, #Hsy, Hlen, Hao, Hcp, Hpath, Hres⟩
        icases HW with ⟨Hw, HPs, Hlc, #HL'⟩
        iunfold walHistLaws at HL'
        icases HL' with ⟨-, -, -, -, -, #Hre⟩
        -- (reopen): the slot's quarter of `γhw2` and the closed handle's keep
        imod Hre $$ %Hs2 HPs Hlc Hnc with ⟨Hnc, Hq2, ⟨%h0, %ha0, -, Hkp⟩, Hk⟩
        ihave Hkp : srvWalKeep h $$ [Hkp]
        · rw [← srvWalKeep_eq h0 h ha0]; iexact Hkp
        imod (walStoreR_reopenStep hStep cfg h.toWalA X γw γk γhw γhw2 γnm γds tok h rfl
          (o.closedAt md Hs2 c2 H2) σ2 md c2 H2 Hs2.length rfl rfl hR hRF hRH hdir (⊤ \ ↑Ns) hNs w' qp')
          $$ [HSl Hw Hq2 Hkp Hnc Hwf Hpur Hlen Hao Hcp Hpath Hres] with ⟨Hnc, HP2, Hfr⟩
        · iframe HSl Hw Hq2 Hkp Hnc Hwf Hpur Hsy Hlen Hao Hcp Hpath Hres
        iunfold walOpenPost2H at HP2
        icases HP2 with ⟨%h', %σ', ⟨%h0', #HS0, #HS2⟩, %hp', Hst', Hg', HH', Hkp', Hok'⟩
        ihave Hok' := (wal.restartOkL_share cfg _ _ w' h' σ' _).1 $$ Hok'
        icases Hok' with ⟨Ho', Hpr', %hw', %hr', Hm', %hd', #Hsy', %hf'⟩
        ihave #Hsyh : walHSyncedLb h' (walRestartHist (o.closedAt md Hs2 c2 H2).Hs).length $$ []
        · unfold walHSyncedLb; iexact Hsy'
        have hp2 : h'.toWalA = h.toWalA ∧ walRead (walRestartHist (o.closedAt md Hs2 c2 H2).Hs) = walRead Hs2 ∧
            walOkFrom (walRestartHist (o.closedAt md Hs2 c2 H2).Hs).length
              (walRestartHist (o.closedAt md Hs2 c2 H2).Hs) ∧ ¬ catchUpInLogσ σ (uint.nat i) t ∧
            walRead (walRestartHist (o.closedAt md Hs2 c2 H2).Hs) ≠ some σ := by
          rw [hRH']; exact ⟨hp'.1, rfl, hok2, hnin, hne2⟩
        imod Hk $$ %h' %_ %hp2 HS2 Hkp' HH' Hsyh with HQa'
        imodintro
        iframe Hnc Hfr
        iunfold walOpenPost2
        iexists h', σ'
        isplitl []
        · iexists h0'; iframe HS0 HS2
        iframe Hst' Hg' HQa' Hsyh
        isplitr
        · ipureintro; exact hp'
        iapply (wal.restartOkL_share cfg _ _ w' h' σ' _).2
        iframe Ho' Hpr' Hm' Hsy'
        ipureintro; exact ⟨hw', hr', hd', hf'⟩)
      cfg sp ⟨some c, some i, some t, []⟩ qp walStoreN_sub_walAuMask hnf hdir hdne hia hca hpf)
    $$ [Hsnap Hunl Hcpd Hw HPs Hlc2 Hpath Hres Hcpr]
    as %w' %hp %esl %sp' %mp ⟨%hsp, Hsnap, Hfr, Hmp, %σr, %esL, Hhs, Hesl, Hents, %hrd, Hpost⟩
  · iframe Hzap Hsnap
    isplitl [Hunl Hcpd]
    · unfold walFilesH; iframe Hunl Hcpd
    isplitr
    · iintro !>; ileft; ipureintro; intro dd hdd; rw [← walClosed_newestPair hdd, hb]
    isplitl [Hw HPs Hlc2]
    · iframe Hw HPs Hlc2 HL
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
  isplitl [Hpost]
  · iunfold catchUpPostWA
    iright
    iexists rt, cs, al
    isplitr
    · ipureintro; exact ⟨hrt, hcs, hpair.symm⟩
    iframe Hrc
    iright
    iexists c2, H2
    isplitr
    · ipureintro; exact hr2
    iapply (walOpenPost2_cfg cfg cfgS h.toWalA X γw γhw γhw2 tok Qa _ md w' hdirS)
    iexact Hpost
  isplitl [Hpool Htt Hown]
  · iunfold catchUpBkAt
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
  ipureintro; exact ⟨hrr.1, hrr.2, walReadAllOk_entsSized hdd.1.2.2.2.2.2.2.2 hrdall⟩

/-- **Catch-up's `Save(st, nil)` update with its commit packaged** (`catchUp_saveKitAU` and `aupdD_comm_wand`): the
commit's resources given to the caller's wand `Q'`. -/
theorem catchUp_saveKitAUQ (h : WalH GF) (a : WalA GF) (ha : h.toWalA = a) (cl : Cluster) (σ : StorContents)
    (i t : w64) (D : backend.Data) (Ns : Namespace) (γhw γhw2 : GName) (Ho : WalHist) (Pc : IProp GF) (Pshut : WalHist → IProp GF)
    (Qa : WalH GF → WalHist → IProp GF) (Hc : WalHist) (σ0 : StorContents) (rt : w64)
    (cs : ConfStateM) (al : Bool) (R : IProp GF) (Q' : WalDur → IProp GF)
    (hpre : σ.commit < uint.nat i ∧ rt ≠ W64 0 ∧ v3ConfStateIs D cs ∧
      catchUpRecCase Ho σ i t rt cs al Hc (WalOpG.save (catchUpHS σ.hs i t rt) []) ∧
      walRead (Hc ++ [WalOpG.save (catchUpHS σ.hs i t rt) []]) = some σ0) :
    walHistLaws Ns a γhw γhw2 Ho cl σ i t D Pc Pshut Qa ∗ Qa h Hc ∗ □ srvRtCert cl i rt ∗ R ∗
      (∀ d : WalDur, ⌜walSrvHist d.H = Hc ∧ walHistFacts h (walSrvHist d.H ++ [WalOpG.save (catchUpHS σ.hs i t rt) []])⌝ -∗
        Qa h (walSrvHist d.H ++ [WalOpG.save (catchUpHS σ.hs i t rt) []]) -∗ R -∗ Q' d) ⊢
      (letI := a.W
      iprop(AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI a.dir h.γ.inc d ∗ ⌜d.sized = true⌝ }> @ WalFs.walAuMask, ∅
        <{ WalFs.walDiskAtI a.dir h.γ.inc
            { d with H := d.H ++ [(WalOpG.save (catchUpHS σ.hs i t rt) ([] : List EntryM)).toRaw] },
          COMM Q' d }>)) := by
  iintro ⟨#HL, HQ, #Hrc, HR, Hw⟩
  iapply (aupdD_comm_wand WalFs.walAuMask _ _
    (fun d => iprop(⌜walSrvHist d.H = Hc ∧ walHistFacts h (walSrvHist d.H ++ [WalOpG.save (catchUpHS σ.hs i t rt) []])⌝ ∗
      Qa h (walSrvHist d.H ++ [WalOpG.save (catchUpHS σ.hs i t rt) []]) ∗ R)) Q')
  isplitl [HQ HR]
  · iapply (catchUp_saveKitAU h a ha cl σ i t D Ns γhw γhw2 Ho Pc Pshut Qa Hc σ0 rt cs al R hpre)
    iframe HL HQ Hrc HR
  · iintro %d ⟨%hH, HQ, HR⟩
    iapply Hw $$ %d %hH HQ HR

/-- **Catch-up's `SaveSnapshot` update with its commit packaged** (`catchUp_snapKitAU`, the history's lower bound
dropped). -/
theorem catchUp_snapKitAUQ (h : WalH GF) (a : WalA GF) (ha : h.toWalA = a) (cl : Cluster) (σ : StorContents)
    (i t : w64) (D : backend.Data) (Ns : Namespace) (γhw γhw2 : GName) (Ho : WalHist) (Pc : IProp GF) (Pshut : WalHist → IProp GF)
    (Qa : WalH GF → WalHist → IProp GF) (Hc : WalHist) (σ0 : StorContents) (rt : w64)
    (cs : ConfStateM) (al : Bool) (R : IProp GF) (Q' : WalDur → IProp GF)
    (hpre : σ.commit < uint.nat i ∧ rt ≠ W64 0 ∧ v3ConfStateIs D cs ∧
      catchUpRecCase Ho σ i t rt cs al Hc (WalOpG.snap (catchUpMeta cs i t) al) ∧
      walRead (Hc ++ [WalOpG.snap (SnapshotMetadataM.mk cs i t) al]) = some σ0) :
    walHistLaws Ns a γhw γhw2 Ho cl σ i t D Pc Pshut Qa ∗ Qa h Hc ∗ □ srvRtCert cl i rt ∗ R ∗
      (∀ d : WalDur, ⌜walSrvHist d.H = Hc⌝ -∗ Qa h (walSrvHist d.H ++ [WalOpG.snap (SnapshotMetadataM.mk cs i t) al]) -∗ R -∗ Q' d) ⊢
      (letI := a.W
      iprop(AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI a.dir h.γ.inc d ∗ ⌜d.sized = true⌝ }> @ WalFs.walAuMask, ∅
        <{ WalFs.walDiskAtI a.dir h.γ.inc { d with H := d.H ++ [WalOpG.snap (SnapshotMetadataM.mk cs i t) al] },
          COMM Q' d }>)) := by
  iintro ⟨#HL, HQ, #Hrc, HR, Hw⟩
  iapply (aupdD_comm_wand WalFs.walAuMask _ _
    (fun d => iprop((⌜walSrvHist d.H = Hc ∧ walHistFacts h (walSrvHist d.H ++ [WalOpG.snap (SnapshotMetadataM.mk cs i t) al])⌝ ∗
      Qa h (walSrvHist d.H ++ [WalOpG.snap (SnapshotMetadataM.mk cs i t) al]) ∗ R) ∗
      monoListLbOwn h.γh (d.H ++ [WalOpG.snap (SnapshotMetadataM.mk cs i t) al]))) Q')
  isplitl [HQ HR]
  · have e := catchUp_snapKitAU h a ha cl σ i t D Ns γhw γhw2 Ho Pc Pshut Qa Hc σ0 rt cs al R hpre
    unfold catchUpMeta at e
    iapply e
    iframe HL HQ Hrc HR
  · iintro %d ⟨⟨%hH, HQ, HR⟩, -⟩
    iapply Hw $$ %d %hH.1 HQ HR

/-- **Catch-up's `Close` update with its commit packaged** (`catchUp_closeKitAU`). -/
theorem catchUp_closeKitAUQ (h : WalH GF) (a : WalA GF) (ha : h.toWalA = a) (cl : Cluster) (σ : StorContents)
    (i t : w64) (D : backend.Data) (Ns : Namespace) (γhw γhw2 : GName) (Ho : WalHist) (Pc : IProp GF) (Pshut : WalHist → IProp GF)
    (Qa : WalH GF → WalHist → IProp GF) (Hc : WalHist) (R : IProp GF) (Q' : WalDur → IProp GF) :
    walHistLaws Ns a γhw γhw2 Ho cl σ i t D Pc Pshut Qa ∗ Qa h Hc ∗ R ∗
      (∀ d : WalDur, ⌜walSrvHist d.H = Hc⌝ -∗ Qa h (walSrvHist d.H) -∗ R -∗ Q' d) ⊢
      (letI := a.W
      iprop(AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI a.dir h.γ.inc d }> @ WalFs.walAuMask, ∅
        <{ WalFs.walDiskAtI a.dir h.γ.inc d, COMM Q' d }>)) := by
  iintro ⟨#HL, HQ, HR, Hw⟩
  iapply (aupdD_comm_wand WalFs.walAuMask _ _
    (fun d => iprop(⌜walSrvHist d.H = Hc⌝ ∗ Qa h (walSrvHist d.H) ∗ R)) Q')
  isplitl [HQ HR]
  · iapply (catchUp_closeKitAU h a ha cl σ i t D Ns γhw γhw2 Ho Pc Pshut Qa Hc R)
    iframe HL HQ HR
  · iintro %d ⟨%hH, HQ, HR⟩
    iapply Hw $$ %d %hH HQ HR

/-- (`lensA.hkit` in the store's instance) **The write kit**: from the first open's result at the share's names, the
caller's state, hook and slot quarter (`Kr`), the backend (`catchUpBkAt D kb Wb Pk bk be`), the read's fact `CIf` (pinning the read
to `(i, t)`) and its raft term's view (`hV`: nonzero and certified), two later credits and what the open left. The
share's whole (`catchUpShare`) from `wal.restartOkL_share`; case (A)'s `Save(st, nil)` update over code's history,
committing to `catchUpQsv`'s case (A) arm; case (B)'s backend, the snapshot record's bound (fewer than `2^32` members,
`hDm`), the chained `SaveSnapshot`, `Save` and `Close` updates (`catchUpQsn`, `catchUpQsv`'s case (B) arm,
`catchUpQcl`) and the reopen (`catchUpStore_reopen`). -/
theorem catchUpStore_kit (hStep : bootstrap.walHandleStepK.law (GF := GF) (hG := hG))
    (hC : bootRestartG.callees (GF := GF) (hG := hG))
    (cfgS : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) [Timeless tok] (o : WalRPh)
    (σ : StorContents) (md : WalMeta) (cl : Cluster) (i t : w64) (D : backend.Data)
    (kb : mvcc.KBReal) (Wb Pk : IProp GF) (bk : GMap GoString backend.BktData) (Qa : WalH GF → WalHist → IProp GF)
    (CIf : MetaCI → IProp GF) (ViewR : Option (w64 × w64) → IProp GF)
    (Ns : Namespace) (Pc : IProp GF) (Pshut : WalHist → IProp GF) (hNs : (↑walStoreN : CoPset) ⊆ ⊤ \ ↑Ns)
    (hCI : ∀ m, CIf m ⊢ ⌜m = (i, t)⌝)
    (hV : ∀ ci rt : w64, ViewR (some (ci, rt)) ⊢ |={⊤}=> ⌜rt ≠ W64 0⌝ ∗ □ srvRtCert cl ci rt)
    (hHf : ∃ d, walFilesFactsC o.ic.1 o.ic.2 σ o.Hs d) (hrf : walReadFacts σ) (hσ : walRead o.Hs = some σ)
    (hi : uint.nat i ≤ 2 ^ 61 - 1) (hdirS : a.dir = cfgS.DedicatedWALDir') (hAF : walAreaFacts a)
    (hdne : a.dir ≠ [])
    (hX2 : ∀ (Hs2 : WalHist) (c2 : StorContents) (H2 : List StorContents),
      (∃ (rt : w64) (cs : ConfStateM) (al : Bool), Hs2 = (catchUpRes σ o.Hs i t rt cs al).2) →
      ¬ catchUpInLogσ σ (uint.nat i) t → c2 :: H2 = walReadsOf Hs2 →
      X o.drop.w ⊢ X (o.closedAt md Hs2 c2 H2).w)
    (hDm : ∀ (bk : GMap GoString backend.BktData) (keys : List w64), membership.membersDecode bk →
      (D.lookup go!"members").getD ∅ = (bk.lookup go!"members").getD ∅ →
      (∀ k, k ∈ keys ↔ ((membership.membersOfBk bk).1 !! k).isSome) → keys.Nodup → keys.length < 2 ^ 32)
    (inj : go.BasicIntoValInj) (w : Loc) (γs : WalFs.WalShN) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (bw : bootstrappedWAL) (be : GoInterface) (sdq : DFrac) (so : Option SnapC) (esL : List Loc)
    (ents : List EntryM) (ci ciTerm rt : w64) (qp : Qp)
    (hw : bw.w' = w) (hc : uint.nat σ.hs.Commit' < uint.nat ci) (hct : ciTerm ≠ W64 0)
    (hp : snapPairOf (so.map SnapC.model) = basePair σ) (he : ents.map walEntUnwrap = σ.ents)
    (hnf : cfg.UnsafeNoFsync' = false) (hdir : a.dir = cfg.DedicatedWALDir') :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; letI := inj
    catchUpPostWg cfgS a X γw γk γhw γhw2 γnm γds tok Qa o σ md w γs ∗
      iprop(walHistLaws Ns a γhw γhw2 o.Hs cl σ i t D Pc Pshut Qa ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ walAreaInv a) ∗
      catchUpBkAt D kb Wb Pk bk be ∗ □ CIf (ci, ciTerm) ∗ ViewR (some (ci, rt)) ∗ £ 2 ∗ zapLoggerOk cfg.Logger' ∗
      snapOptCC bw.snapshot' sdq so ∗ bw.ents' ↦*□ esL ∗ WalFs.walEntsIn walSrvP esL ents ∗
      Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
      WalFs.walAreaRes a.jr ⊢
    |={⊤}=> catchUpKit cfg bw σ.hs be a inj γs sdq so esL ents ci ciTerm rt
      (catchUpQsv a X γw γk γhw γhw2 γnm γds tok o σ md cl i t D kb Wb Pk bk Qa w γs be qp)
      (catchUpQsn a X γw γk γhw γhw2 γnm γds tok o σ md i t D Qa w γs qp)
      (catchUpQcl a X γw γk γhw γhw2 γnm γds tok o σ md cl i t D Qa w γs qp)
      (catchUpKB cfgS a X γw γk γhw γhw2 γnm γds tok o σ md cl i t D kb Wb Pk bk Qa CIf be qp)) := by
  iintro ⟨HPg, ⟨#HL, #Hpk, #Hai⟩, Hbk, #HCI, HV, Hlc, #Hzap, Hsnap, Hes, Hents, Hcp, Hpath, Hres⟩
  ihave %hm := hCI (ci, ciTerm) $$ HCI
  obtain ⟨hci, hct'⟩ := Prod.mk.inj hm
  subst hci hct'
  imod hV ci rt $$ HV with ⟨%hrt, #Hrc⟩
  obtain ⟨d0, hf0⟩ := hHf
  have hm0 : walCommitMono o.Hs := hf0.2.2.2.1
  have hc' : σ.commit < uint.nat ci := hc
  have hidx := catchUp_entsIdx hrf hp he
  iunfold catchUpPostWg at HPg
  icases HPg with ⟨%h, %hh, Hok, HR⟩
  obtain ⟨ha, hγ⟩ := hh
  subst ha hγ hw
  ihave Hok := (wal.restartOkL_share cfgS o.ic.1 o.ic.2 _ h σ o.Hs).1 $$ Hok
  icases Hok with ⟨Ho, Hpw, %hhw, %-, -, %-, -, %-⟩
  iunfold storage.walOpen at Ho
  icases Ho with ⟨Hws, #Hao, #Hl0⟩
  iunfold walPurgeRight at Hpw
  iunfold walRestartPostR at HR
  icases HR with ⟨#HS, %hpr, #Hst, Hg, Hp2, Hk, HQa, -⟩
  ihave HRest : catchUpRest h.toWalA X γw γk γhw γhw2 γnm γds tok o md h $$ [Hg Hp2 Hk]
  · iunfold catchUpRest; iframe HS Hst Hg Hp2 Hk; ipureintro; exact hpr
  iunfold catchUpBkAt at Hbk
  icases Hbk with ⟨%hbk, #HisB, Hpool, Htt, #HnoC, Hown⟩
  obtain ⟨cs0, hcs0⟩ := v3ConfStateIs_exists D bk hbk.2.1 hbk.2.2.2.2.2
  ihave HFr : catchUpFrame h.toWalA qp $$ [Hpath Hres]
  · iunfold catchUpFrame; iframe Hpath Hres
  imodintro
  iunfold catchUpKit
  iframe Hzap Hsnap Hes Hents
  isplitr
  · ipureintro; exact hidx
  isplitl [Hws Hpw Hcp]
  · iunfold catchUpShare; rw [← hhw]; iframe Hws Hpw Hao Hcp
  isplit
  · -- case (A): `Save(st, nil)` on the open handle
    iintro %hin
    have hinσ := catchUpInLog_σ hp he hidx hin
    have hRd := catchUpRes_read (cs := cs0) (al := false) (rt := rt) (t := ciTerm) hσ hm0 hc'
    unfold catchUpRes at hRd
    simp only [hinσ, ↓reduceIte] at hRd
    iexists true
    iapply (catchUp_saveKitAUQ h h.toWalA rfl cl σ ci ciTerm D Ns γhw γhw2 o.Hs Pc Pshut Qa (walRestartHist o.Hs) _ rt
      cs0 false iprop(£ 2 ∗ catchUpRest h.toWalA X γw γk γhw γhw2 γnm γds tok o md h ∗
        catchUpFrame h.toWalA qp ∗ backend.bkRPool kb.γB kb.P kb.be ∗
        threadTok ∗ backend.rbOwnIn kb.γB membership.memberBkts bk)
      _ ⟨hc', hrt, hcs0, .inl ⟨rfl, rfl, hinσ⟩, hRd⟩)
    iframe HL HQa Hrc Hlc HRest HFr Hpool Htt Hown
    iintro %d %hH HQa ⟨Hlc, HRest, HFr, Hpool, Htt, Hown⟩
    iunfold catchUpFrame at HFr
    icases HFr with ⟨Hpath, Hres⟩
    iunfold catchUpQsv
    rw [← hhw]
    iexists h, rt
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hrt⟩
    iframe Hrc HQa HRest Hlc Hpath Hres
    isplitr
    · ipureintro; exact hH.2
    ileft
    iframe Hl0
    isplitr
    · ipureintro; exact ⟨hH.1, hinσ⟩
    isplitl [Hpool Htt Hown]
    · iunfold catchUpBkAt
      iframe HisB Hpool Htt HnoC Hown
      ipureintro; exact hbk
    ipureintro; exact ⟨cs0, hcs0⟩
  · -- case (B): the snapshot record, the hard state, `Close`, the reopen
    iintro %hnin
    have hninσ : ¬ catchUpInLogσ σ (uint.nat ci) ciTerm := fun h' => hnin (catchUpInLog_of_σ hp he hidx h')
    isplitr
    · ipureintro; omega
    iexists kb, Wb, Pk, bk
    isplitr
    · ipureintro; exact ⟨hbk.1, hbk.2.1, hbk.2.2.1, hbk.2.2.2.1, hbk.2.2.2.2.1⟩
    iframe HisB Hpool Htt HnoC Hown
    iintro %keys %hkeys
    have hcsK := v3ConfStateIs_of_keys D bk hbk.2.1 hbk.2.2.2.2.2 keys hkeys.1 hkeys.2
    isplitr
    · iintro %al
      ipureintro
      show (WalEnc.snapEnc (walSnapCanon _ al)).length < 2 ^ 40
      apply walSnapCanon_enc_len
      have h1 := length_filter_not_add (membership.learnerOfBk bk) keys
      have h2 := hDm bk keys hbk.2.1 hbk.2.2.2.2.2 hkeys.1 hkeys.2
      simp only [List.length_nil, Nat.add_zero]
      omega
    generalize ConfStateM.mk (keys.filter (fun k => !(membership.learnerOfBk bk k)))
      (keys.filter (membership.learnerOfBk bk)) [] [] false = csK at hcsK ⊢
    isplitl [HQa Hlc HRest HFr]
    · iintro %al
      have hRs : walRead (walRestartHist o.Hs ++
          [WalOpG.snap (catchUpMeta csK ci ciTerm) al]) = some σ := by
        rw [walRead_snoc_snap_above _ _ _ (by rw [catchUp_lastHS_restart hσ]; exact hc), walRead_restartHist]
        exact hσ
      iexists true
      iapply (catchUp_snapKitAUQ h h.toWalA rfl cl σ ci ciTerm D Ns γhw γhw2 o.Hs Pc Pshut Qa (walRestartHist o.Hs) σ rt
        _ al iprop(£ 2 ∗ catchUpRest h.toWalA X γw γk γhw γhw2 γnm γds tok o md h ∗ catchUpFrame h.toWalA qp)
        _ ⟨hc', hrt, hcsK, .inr (.inl ⟨rfl, rfl, hninσ⟩), hRs⟩)
      iframe HL HQa Hrc Hlc HRest HFr
      iintro %d %hH HQa ⟨Hlc, HRest, HFr⟩
      iunfold catchUpFrame at HFr
      icases HFr with ⟨Hpath, Hres⟩
      iunfold catchUpQsn
      iexists h, csK, al
      iframe HQa Hlc HRest Hpath Hres
      ipureintro; exact ⟨rfl, rfl, hhw, rfl, hH, hninσ, hcsK⟩
    isplitr
    · -- `Save(st, nil)` after the snapshot record
      iintro %d1 HQn
      iunfold catchUpQsn at HQn
      icases HQn with ⟨%h', %cs, %al, %hq, HQa, Hlc, HRest, Hpath, Hres⟩
      ihave HFr : catchUpFrame h.toWalA qp $$ [Hpath Hres]
      · iunfold catchUpFrame; iframe Hpath Hres
      obtain ⟨ha', hγ', hw', hmeta, hd1, -, hcs⟩ := hq
      have hRd : walRead (walSrvHist d1.H ++ [WalOpG.snap (SnapshotMetadataM.mk csK ci ciTerm) al] ++
          [WalOpG.save (catchUpHS σ.hs ci ciTerm rt) []]) = some (catchUpRes σ o.Hs ci ciTerm rt cs al).1 := by
        have e := catchUpRes_read (cs := cs) (al := al) (rt := rt) (t := ciTerm) hσ hm0 hc'
        rw [hd1, hmeta, List.append_assoc]
        rw [catchUpRes_B hninσ] at e ⊢
        exact e
      iexists true
      rw [← hγ']
      iapply (catchUp_saveKitAUQ h' h.toWalA ha' cl σ ci ciTerm D Ns γhw γhw2 o.Hs Pc Pshut Qa
        (walSrvHist d1.H ++ [WalOpG.snap (SnapshotMetadataM.mk csK ci ciTerm) al]) _ rt cs al
        iprop(£ 2 ∗ catchUpRest h.toWalA X γw γk γhw γhw2 γnm γds tok o md h' ∗ catchUpFrame h.toWalA qp)
        _ ⟨hc', hrt, hcs, .inr (.inr ⟨by rw [hd1, hmeta], rfl, hninσ⟩), hRd⟩)
      iframe HL HQa Hrc Hlc HRest HFr
      iintro %d %hH HQa ⟨Hlc, HRest, HFr⟩
      iunfold catchUpFrame at HFr
      icases HFr with ⟨Hpath, Hres⟩
      iunfold catchUpQsv
      iexists h', rt
      isplitr
      · ipureintro; exact ⟨ha', rfl, hw', rfl, hrt⟩
      iframe Hrc HQa HRest Hlc Hpath Hres
      isplitr
      · ipureintro; exact hH.2
      iright
      iexists cs, al
      ipureintro
      exact ⟨by rw [hH.1, hd1, hmeta], hninσ, hcs⟩
    isplitr
    · -- `Close`
      iintro %d2 HQv
      iunfold catchUpQsv at HQv
      icases HQv with ⟨%h', %rt', %hq, #Hrc', %-, HQa, HRest, Hlc, Hpath, Hres, Harm⟩
      ihave HFr : catchUpFrame h.toWalA qp $$ [Hpath Hres]
      · iunfold catchUpFrame; iframe Hpath Hres
      obtain ⟨ha', hγ', hw', hst, hrt'⟩ := hq
      icases Harm with (⟨%hA, -⟩ | ⟨%cs, %al, %hB⟩)
      · iexfalso; ipureintro; exact hninσ hA.2
      obtain ⟨hB1, -, hcs⟩ := hB
      rw [← hγ']
      iapply (catchUp_closeKitAUQ h' h.toWalA ha' cl σ ci ciTerm D Ns γhw γhw2 o.Hs Pc Pshut Qa _
        iprop(£ 2 ∗ catchUpRest h.toWalA X γw γk γhw γhw2 γnm γds tok o md h' ∗ catchUpFrame h.toWalA qp))
      iframe HL HQa Hlc HRest HFr
      iintro %d %hH HQa ⟨Hlc, HRest, HFr⟩
      iunfold catchUpFrame at HFr
      icases HFr with ⟨Hpath, Hres⟩
      have hH2 : walSrvHist d.H = (catchUpRes σ o.Hs ci ciTerm rt' cs al).2 := by
        rw [hH, hB1, catchUpRes_B hninσ, hst]; simp
      iunfold catchUpQcl
      iexists h', rt', cs, al
      isplitr
      · ipureintro; exact ⟨ha', rfl, hw', hH2, hninσ, hrt', hcs⟩
      iframe Hrc' HQa Hlc HRest Hpath Hres
    · -- the reopen
      iintro %sp %c %d3 %- Hsnap HQc #Hsy3 Hunl Hcpd Hcpr #Hao' Hpool Htt Hown
      iapply (catchUpStore_reopen hStep hC cfgS cfg h.toWalA X γw γk γhw γhw2 γnm γds tok o σ md cl ci ciTerm D Qa
        CIf Ns Pc Pshut hNs ⟨d0, hf0⟩ hrf hσ hi hc hct hdirS hnf hdir hAF hdne hX2 be kb Wb Pk bk hbk bw.w' h.γ qp sp c d3)
      iframe Hpk Hai HL Hzap HCI HisB HnoC Hsnap HQc Hsy3 Hunl Hcpd Hcpr Hao' Hpool Htt Hown

/-- (4(b) steps 5-6, A3) **The restart store's instance of `bootRestartG.lensA`**: `bootRestartG.lens_storeR`, with
`PostWg := catchUpPostWg`, `PostWA := catchUpPostWA`, `Kr :=` the caller's state at `walRestartHist o.Hs`, its hook,
the slot's quarter of `γhw2`, the package's init and the area's invariants, `KrB := catchUpBkAt D kb Wb Pk bk` (P16-1), and the kit's posts
`catchUpQsv`/`catchUpQsn`/`catchUpQcl`/`catchUpKB`. Its hypotheses beyond `lens_storeR`'s, for A6: the read's fact
pins the read to the contract's `(i, t)` (`hCI`); the raft-term view gives a nonzero certified term (`hV`); the
original files' facts (`hHf`, R12-2: the store's closed rows have them); `i` within the index bound (`hi`); the
area's facts; the extra body survives case (B)'s `Close` (`hX2`, from `walGrowStable`); fewer than `2^32` members in
`D` (`hDm`, P13-2 (ii)). -/
def bootRestartG.lensA_storeR (hStep : bootstrap.walHandleStepK.law (GF := GF) (hG := hG))
    (hC : bootRestartG.callees (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF)
    (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (hX : walDropStable X) (γw γk γhw γhw2 γnm γds : GName)
    (tok : IProp GF) [Timeless tok]
    (o : WalRPh) (σ : StorContents) (md : WalMeta) (c : StorContents) (H : List StorContents) (m : Nat)
    (ho : o.w = .made md (c :: H) m) (hdr : o.dr = false) (hσ : walRead o.Hs = some σ) (hc : 0 < σ.commit)
    (hrf : walReadFacts σ) (hdir : a.dir = cfg.DedicatedWALDir')
    (cl : Cluster) (i t : w64) (D : backend.Data)
    (kb : mvcc.KBReal) (Wb Pk : IProp GF) (bk : GMap GoString backend.BktData) (Qa : WalH GF → WalHist → IProp GF)
    (CIf : MetaCI → IProp GF) (ViewR : Option (w64 × w64) → IProp GF)
    (Ns : Namespace) (Pc : IProp GF) (Pshut : WalHist → IProp GF) (hNs : (↑walStoreN : CoPset) ⊆ ⊤ \ ↑Ns)
    (hCI : ∀ m, CIf m ⊢ ⌜m = (i, t)⌝)
    (hV : ∀ ci rt : w64, ViewR (some (ci, rt)) ⊢ |={⊤}=> ⌜rt ≠ W64 0⌝ ∗ □ srvRtCert cl ci rt)
    (hHf : ∃ d, walFilesFactsC o.ic.1 o.ic.2 σ o.Hs d) (hi : uint.nat i ≤ 2 ^ 61 - 1)
    (hAF : walAreaFacts a) (hdne : a.dir ≠ [])
    (hX2 : ∀ (Hs2 : WalHist) (c2 : StorContents) (H2 : List StorContents),
      (∃ (rt : w64) (cs : ConfStateM) (al : Bool), Hs2 = (catchUpRes σ o.Hs i t rt cs al).2) →
      ¬ catchUpInLogσ σ (uint.nat i) t → c2 :: H2 = walReadsOf Hs2 →
      X o.drop.w ⊢ X (o.closedAt md Hs2 c2 H2).w)
    (hDm : ∀ (bk : GMap GoString backend.BktData) (keys : List w64), membership.membersDecode bk →
      (D.lookup go!"members").getD ∅ = (bk.lookup go!"members").getD ∅ →
      (∀ k, k ∈ keys ↔ ((membership.membersOfBk bk).1 !! k).isSome) → keys.Nodup → keys.length < 2 ^ 32) :
    bootRestartG.lensA (GF := GF) (hG := hG) walStoreN
      (walRWB γw γk γhw γhw2 iprop(Pc ∗ walHistLaws Ns a γhw γhw2 o.Hs cl σ i t D Pc Pshut Qa)) (walClosedRowsX a X)
      (fun _ => iprop(True))
      iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok ∗
        walAreaInv a) a o.ic.1 o.ic.2 o.iw σ o.Hs o o.drop
      (bootWalPostG cfg a o.ic.1 o.ic.2 σ o.Hs (walRestartPostR a X γw γk γhw γhw2 γnm γds tok Qa o md))
      iprop(walHistLaws Ns a γhw γhw2 o.Hs cl σ i t D Pc Pshut Qa ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ walAreaInv a)
      (catchUpBkAt D kb Wb Pk bk) ViewR CIf :=
  { bootRestartG.lens_storeR hStep cfg a X hX γw γk γhw γhw2 γnm γds tok o σ md c H m ho hdr hσ hc hrf hdir
      Ns cl i t D Pc Pshut Qa hNs with
    PostWA := catchUpPostWA cfg a X γw γk γhw γhw2 γnm γds tok o σ md cl i t D Qa
    PostWg := catchUpPostWg cfg a X γw γk γhw γhw2 γnm γds tok Qa o σ md
    hγ := fun w => catchUpStore_hγ cfg a X γw γk γhw γhw2 γnm γds tok Qa o σ md w
    hsame := fun w γs => catchUpStore_hsame cfg a X γw γk γhw γhw2 γnm γds tok o σ md cl i t D _ Qa w γs
    Qsv := fun w γs be qp => catchUpQsv a X γw γk γhw γhw2 γnm γds tok o σ md cl i t D kb Wb Pk bk Qa w γs be qp
    Qsn := fun w γs _ qp => catchUpQsn a X γw γk γhw γhw2 γnm γds tok o σ md i t D Qa w γs qp
    Qcl := fun w γs _ qp => catchUpQcl a X γw γk γhw γhw2 γnm γds tok o σ md cl i t D Qa w γs qp
    KB := fun _ _ be qp => catchUpKB cfg a X γw γk γhw γhw2 γnm γds tok o σ md cl i t D kb Wb Pk bk Qa CIf be qp
    hkit := fun inj w γs cfg' bw be sdq so esL ents ci ciTerm rt qp hw hc' hct hp he hnf hdir' =>
      catchUpStore_kit hStep hC cfg a X γw γk γhw γhw2 γnm γds tok o σ md cl i t D kb Wb Pk bk Qa CIf ViewR Ns Pc Pshut
        hNs hCI hV hHf
        hrf hσ hi hdir hAF hdne hX2 hDm inj w γs cfg' bw be sdq so esL ents ci ciTerm rt qp hw hc' hct hp he hnf hdir'
    hA := fun inj w γs bw be so ents ci ciTerm rt qp d hw hc' _ hp he hin =>
      catchUpStore_hA (inj := inj) cfg a X γw γk γhw γhw2 γnm γds tok o σ md cl i t D kb Wb Pk bk Qa CIf hCI hHf hrf
        hσ hi hdir w γs bw be so ents ci ciTerm rt qp d hw hc' hp he hin
    hB := fun w γs be qp w' hp esl sp' mp => by
      unfold catchUpKB
      iintro H
      imodintro
      iexact H
    hclose := fun inj w γs => by
      iintro ⟨HP, #HL, -⟩
      iunfold catchUpPostWg at HP
      iapply (catchUpStore_close (inj := inj) cfg a X γw γk γhw γhw2 γnm γds tok o σ md Ns cl i t D Pc Pshut Qa
        iprop(True) w γs)
      isplitl [HP]
      · iexact HP
      isplit
      · iexact HL
      · itrivial }

end lens

end Robust
end EtcdGrove
end Perennial
