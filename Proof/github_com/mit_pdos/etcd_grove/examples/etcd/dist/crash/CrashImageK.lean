/- Lean-first (no Rocq counterpart).

# B4-R stage R1: the restart image in keep form (drafts; `notes/etcd-crash-b4r.md` §3, §R1)

Draft texts (defs tier, nothing here is used yet) of design (d), and the four checks of §R1:

* `srvCrashRowsK`, `walImgRow`, `bkNameF`, `bkImgRow`: the image's durable rows in crash-surviving form;
* `srvCrashImageAtK`/`srvCrashImageK`/`memberRestartK`: `srvCrashImageAt`/`srvCrashImage`/`memberRestart` over them;
* `srvKBW`, `bkOpenRow`, `srvKeepRF`: the slot's `.restart false o` contents (witness-free);
* `srvFilesLent`: the files lent to the restart crash contract.
* checks c1 (`imageRestAt_putRT`, `imageOk_putRT`, `metaTermOf_putRT`, `v3ConfStateIs_putRT`), c2
  (`walFilesFactsC_restartHist`), c3 (`srvKeepN_*` disjointness). c4 is a negative answer, in the note.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.BackendKeep
public import Proof.go_etcd_io.etcd.server.v3.storage.WalHistLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.BatchLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.SnapImage

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace crashK

open Iris Iris.BI Fs backend bkImage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver


/-! ## c1: the `consistentIndexRaftTerm` key leaves every image row as it is -/

section c1

/-- The backend data after the hook's put of the raft-term key (`ci.UnsafeSave` once `SetRaftTerm` ran). -/
abbrev putRT (D : Data) (v : GoString) : Data :=
  D.insert go_etcd_io.etcd.server.v3.storage.schema.metaName ((bktOf D go_etcd_io.etcd.server.v3.storage.schema.metaName).insert go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes v)

theorem dget_putRT_other {D : Data} {v n k : GoString}
    (h : ¬ (n = go_etcd_io.etcd.server.v3.storage.schema.metaName ∧ k = go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes)) : dget (putRT D v) n k = dget D n k := by
  unfold putRT; rw [dget_put, if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]

theorem lookup_putRT_other {D : Data} {v n : GoString} (h : n ≠ go_etcd_io.etcd.server.v3.storage.schema.metaName) :
    (putRT D v).lookup n = D.lookup n := by
  have := bktOf_insert_lookup D go_etcd_io.etcd.server.v3.storage.schema.metaName (fun b => b.insert go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes v) n
  simp only at this
  unfold putRT; rw [this, if_neg (Ne.symm h)]

theorem meta_not_rest : go_etcd_io.etcd.server.v3.storage.schema.metaName ∉ mvcc.restBuckets := by decide

/-- **c1, the server's rows.** -/
theorem imageRestAt_putRT [GooseExts] {γk : KVNames} {bl : List EntryM} {i : w64} {L : List EntryModel}
    {D : Data} {v : GoString} (h : imageRestAt γk bl i L D) : imageRestAt γk bl i L (putRT D v) := by
  obtain ⟨h1, ⟨t, h2⟩, f, hf, h3⟩ := h
  refine ⟨?_, ⟨t, ?_⟩, f, hf, fun n hn => ?_⟩
  · rw [dget_putRT_other (fun h => ci_ne_rt h.2)]; exact h1
  · rw [dget_putRT_other (fun h => term_ne_rt h.2)]; exact h2
  · rw [lookup_putRT_other (fun he => meta_not_rest (he ▸ hn))]; exact h3 n hn

theorem key_ne_meta : mvcc.keyName ≠ go_etcd_io.etcd.server.v3.storage.schema.metaName := by decide
theorem fin_ne_rt : mvcc.finKeyBytes ≠ go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes := by decide
theorem sched_ne_rt : mvcc.schedKeyBytes ≠ go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes := by decide

/-- **c1, the store's rows** (`mvccImage`'s pure part; `mvccImage D L c u = ⧖ (logCh L) ∗ ⌜imageOk D L c u⌝`, so its
law is this lemma inside mvcc's package). -/
theorem imageOk_putRT {D : Data} {L : mvcc.Log} {c : Int} {u : Bool} {v : GoString}
    (h : mvcc.snap.imageOk D L c u) : mvcc.snap.imageOk (putRT D v) L c u := by
  obtain ⟨rc, ents, hk, hfin, hsch, rest⟩ := h
  refine ⟨rc, ents, fun k => ?_, ?_, ?_, rest⟩
  · rw [dget_putRT_other (fun h => key_ne_meta h.1)]; exact hk k
  · rw [dget_putRT_other (fun h => fin_ne_rt h.2)]; exact hfin
  · rw [dget_putRT_other (fun h => sched_ne_rt h.2)]; exact hsch

/-- **c1, the stored term** (`srvCIPair γ.cl i (metaTermOf D)`'s and `bkTermRow`'s). -/
theorem metaTermOf_putRT {D : Data} {v : GoString} : metaTermOf (putRT D v) = metaTermOf D := by
  unfold metaTermOf
  rw [dget_putRT_other (n := go_etcd_io.etcd.server.v3.storage.schema.metaName) (fun h => term_ne_rt h.2)]

/-- **c1, the membership row** (`confRowW`'s `v3ConfStateIs`). -/
theorem v3ConfStateIs_putRT {D : Data} {v : GoString} {cs : ConfStateM} :
    v3ConfStateIs (putRT D v) cs ↔ v3ConfStateIs D cs := by
  unfold v3ConfStateIs
  rw [lookup_putRT_other (by decide)]

end c1

/-! ## c2: the restart's drop record keeps the files' facts -/

section c2
variable [GooseExts]

/-- **c2**: the files' facts at `Hs` give them at `walRestartHist Hs`, for the durable state `RecordSnapshotDrop`
leaves (its history read back as `walRestartHist Hs`, metadata and flag unchanged, entries sized). -/
theorem walFilesFactsC_restartHist {id cid : w64} {σ : StorContents} {Hs : WalHist} {d d' : WalDur}
    (h : walFilesFactsC id cid σ Hs d) (hH : walSrvHist d'.H = walRestartHist Hs)
    (hm : d'.metadata = d.metadata) (hs : d'.sized = true) (he : walEntsSized d'.H) :
    walFilesFactsC id cid σ (walRestartHist Hs) d' := by
  obtain ⟨-, h2, h3, h4, h5, h6, -, -⟩ := h
  exact ⟨hH, by rw [walRead_restartHist]; exact h2, (walCommitLe_restartHist Hs).2 h3,
    walCommitMono_restartHist h4, walIdxLe_restartHist.2 h5, hm.trans h6, hs, he⟩

end c2

/-! ## c3: the slot's name is disjoint from the masks the lent AUs run at -/

theorem srvKeepN_dbNs (p : GoString) : (↑srvKeepN : CoPset) ## ↑(dbNs p) := by
  unfold srvKeepN dbNs
  exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))

theorem srvKeepN_walN : (↑srvKeepN : CoPset) ## ↑WalFs.walN := by
  unfold srvKeepN WalFs.walN; exact ndot_ne_disjoint nroot (by decide)

theorem srvKeepN_osN : (↑srvKeepN : CoPset) ## ↑Fs.osN := by
  unfold srvKeepN Fs.osN; exact ndot_ne_disjoint nroot (by decide)

theorem srvKeepN_osShN : (↑srvKeepN : CoPset) ## ↑Fs.osShN := by
  unfold srvKeepN Fs.osShN; exact ndot_ne_disjoint nroot (by decide)

/-! ## The image's rows in keep form (§3.1) -/

section rows
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- t7's `srvCrashRows` (`etcd-crash-t7k` `InvRestart.lean:163`) with the snapshot directory's inode `J` named
(the backend row's directory). -/
def srvCrashRowsK (dd : GoString) (a : WalA GF) (J : Fs.Ino) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has
  iprop(WalFs.walCrashTok (W := a.W) ∗
    ∃ jd : Fs.Ino, ⌜(dd, jd) ∈ a.R ∧ (a.r, a.jr) ∈ a.R ∧ a.r ≠ dd ∧ IsUnder a.r a.dir⌝ ∗
      osSpineDur jd [go!"member", go!"snap"] J)

/-- **The WAL row of an image in keep form**: the files as the crash contract takes them (`walFilesRT`: nothing
purged, maybe torn) at `Hs` or at the history `RecordSnapshotDrop` leaves (`walRestartHist Hs`, read-equivalent,
c2), the area's share (`walAreaHeld`), and the area's crash rows. -/
def walImgRow (dd : GoString) (id : w64) (σ : StorContents) (Hs : WalHist) (a : WalA GF) (J : Fs.Ino) :
    IProp GF :=
  iprop((∃ (cid : w64) (Hc : WalHist), ⌜a.dir = srvWalDirOf dd ∧ (Hc = Hs ∨ Hc = walRestartHist Hs)⌝ ∗
      walFilesRT a id cid σ Hc) ∗
    (∃ qp, walAreaHeld a qp) ∗ srvCrashRowsK dd a J)

/-- The name `db` of the snapshot directory `J` naming the backend file `i0` across a crash (`srvDbName`'s rows,
witness-free). -/
def bkNameF [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (R : Roots) (J i0 : Fs.Ino) : IProp GF :=
  iprop(osSharedInv R ∗
    ∃ h : NamesH, osNames J (.only [go!"db"]) (DFrac.own 1) h ∗ nameCrash h J go!"db" (durNamed i0))

/-- **The backend row of an image in keep form** (T10's closed keep without the payload): the settled durable file
(`fileHoldsMDurC`, what a crash leaves, `fileHoldsMDur_crashC`, and what the crash-mode open takes) and its name. -/
def bkImgRow (R : Roots) (J i0 : Fs.Ino) (D : Data) : IProp GF :=
  iprop(⌜∃ c, theFs GF = some c⌝ ∗ onFs (bbolt.fileHoldsMDurC i0 D) ∗ onFs (bkNameF R J i0))

/-- **`srvCrashImageAt` in keep form**: its rows, the files row (`srvFilesCH`) replaced by `walImgRow` and
`bkImgRow`. -/
def srvCrashImageAtK (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) (S : RaftState)
    (σ : StorContents) (i : w64) (A : List EntryModel) (D : backend.Data) (m : Membership)
    (M : GMap Loc MemStorNamesRec) : IProp GF :=
  iprop(nodeVacant γ.cl id ∗ raftState γ.cl id S ∗
    ⌜ρ.rd.raft.raft = γ ∧ ρ.rd.kv.c0 = W64 0⌝ ∗ srvRLogLb ρ.rd.raft A ∗
    ⌜uint.Z i = uint.Z ρ.rd.raft.ai0 + A.length ∧
      imageRestAt ρ.rd.kv γ.boot i (ρ.rd.raft.pre ++ A) D ∧
      imageStOk (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A)⌝ ∗
    (∃ u : Bool, mvcc.api.mvccImage D (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) u) ∗
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) ∗
    confAt γ.cl (uint.nat i) m ∗ confRowW γ.cl i D m ∗
    wal.crashImageR γ.cl S σ ∗
    (letI : MemStorReg GF := ⟨γ.reg⟩; memStorRegAuth M) ∗
    (∃ (Hs : WalHist) (a : WalA GF) (J i0 : Fs.Ino),
      walImgRow dd id σ Hs a J ∗ walDanglingValid γ.cl (γ.snapLoc id) Hs ∗ bkImgRow a.R J i0 D) ∗
    (∃ (γd γm : GName) (c : Nat),
      ⌜γ.snapLoc id = some γd⌝ ∗ snapRowB2 γ dd σ i γd c ∗
      snapDirKeep (config.snapDirOf dd) γd (srvImageM γ.authOn γ)
        (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗
      monoNatAuthOwn γm 1 c))

def srvCrashImageK (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) : IProp GF :=
  iprop(∃ (S : RaftState) (σ : StorContents) (i : w64) (A : List EntryModel)
      (D : backend.Data) (m : Membership) (M : GMap Loc MemStorNamesRec),
    srvCrashImageAtK γ ρ id dd S σ i A D m M)

variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`memberRestart` over the keep-form image** (draft; `MemberGen.lean`'s `memberRestart` with `srvCrashImageK`). -/
def memberRestartK (C : etcd_dist.MemberCl) (id : w64) (dd : GoString) : IProp GF :=
  iprop(∃ (ρo : ReqNames) (γ' : SrvRaft), ⌜(∃ r : GName, γ' = { C.γ with reg := r }) ∧ kvCongr ρo.rd.kv C.γk⌝ ∗
    etcdstart.memberRestartFacts γ' ρo id ∗ srvCrashImageK γ' ρo id dd)

end rows

/-! ## The slot's `.restart false o` contents (§3.2) and the lent files (§3.3) -/

section slot
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`srvKB` without the witness** (`SrvKN` names a WAL handle and `νk`, which do not exist before `newRaftNode`):
the floor `γf` named instead of `k.νk.sd`'s. -/
def srvKBW (γ : SrvRaft) (ρo : ReqNames) (γm γf : GName) (Dl Dn : Data) : IProp GF :=
  iprop(bkPayload γ ρo Dl Dn ∗
    (∃ c : Nat, monoNatAuthOwn γm 1 c ∗
      ⌜c ≤ uint.nat (metaIdxOf Dl) + 1 ∧ c ≤ uint.nat (metaIdxOf Dn) + 1⌝) ∗
    (∃ f : Nat, monoNatAuthOwn γf 1 f ∗ ⌜f ≤ uint.nat (metaIdxOf Dl) ∧ f ≤ uint.nat (metaIdxOf Dn)⌝))

/-- `newRaftNode` picks `νk` with `sd = srvSnapSd γd γf`: the witness-free payload is `srvKB`. -/
theorem srvKB_of_W (k : SrvKN GF) (γf : GName) (Dl Dn : Data) (hsd : k.νk.sd = srvSnapSd k.γd γf) :
    srvKBW k.γ k.ρo k.γm γf Dl Dn ⊢ srvKB k Dl Dn := by
  unfold srvKBW srvKB
  iintro ⟨Hp, Hc, ⟨%f, Hf, %hf⟩⟩
  iframe Hp Hc
  iexists γf, f; iframe Hf; ipureintro; exact ⟨hsd, hf⟩

/-- **The open backend row** (`KeepB` witness-free): the crash-mode commit invariant at the payload `srvKBW`, its
crashed side's token, a later credit, the name `db`. -/
def bkOpenRow (γ : SrvRaft) (ρo : ReqNames) (γm γf : GName) (R : Roots) (J i0 : Fs.Ino) : IProp GF :=
  iprop(∃ (γb : BNames) (P : BParams) (W Pk : IProp GF) (IC : Data → IProp GF) (gic γt : GName),
    cmtInvKc γb P W Pk i0 (srvKBW γ ρo γm γf) IC gic γt ∗ token γt ∗ £ 1 ∗
    ⌜∃ c, theFs GF = some c⌝ ∗ onFs (bkNameF R J i0))

/-- **The slot's `.restart false o` contents** (draft of `srvKeepAt`'s arm): today's (raft's state `Sr`, the
vacancy's crash token, the snapshot directory's keep at `γd'`/`γm`, the key at `(ρo, γm, Dn)`), plus the image's
persistent rows at `(σ, i, A, Dn, m)` (`srvCrashImageAtK`'s pure and persistent rows), the WAL row (`walImgRow`, or
after `openWALFromSnapshot` the open WAL's history handle at `walRestartHist Hs` beside the crash rows), and the
backend row: closed (`bkImgRow` and the payload at `(Dn, Dn)`) or open (`bkOpenRow`). -/
def srvKeepRF (γ : SrvRaft) (id : w64) (dd : GoString) (Sr : RaftState) (kr : SrvKeepKey GF) (o : Bool) :
    IProp GF :=
  iprop(∃ (ρo : ReqNames) (γm γd' γf : GName) (Dn : backend.Data) (σ : StorContents) (Hs : WalHist)
      (i : w64) (A : List EntryModel) (m : Membership) (a : WalA GF) (J i0 : Fs.Ino),
    ⌜γ.snapLoc id = some γd' ∧ srvKeyAt kr (.restart false o) ρo γm Dn⌝ ∗
    raftState γ.cl id Sr ∗ (∃ x, nodeCrashTok γ.cl id x) ∗
    snapDirKeep (config.snapDirOf dd) γd' (srvImageM γ.authOn γ) (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗
    ⌜ρo.rd.raft.raft = γ ∧ uint.Z i = uint.Z ρo.rd.raft.ai0 + A.length ∧
      imageRestAt ρo.rd.kv γ.boot i (ρo.rd.raft.pre ++ A) Dn⌝ ∗
    srvRLogLb ρo.rd.raft A ∗ confAt γ.cl (uint.nat i) m ∗ wal.crashImageR γ.cl Sr σ ∗
    (walImgRow dd id σ Hs a J ∨
      (∃ h : WalH GF, ⌜h.toWalA = a⌝ ∗ walHistH h (walRestartHist Hs) true ∗ srvCrashRowsK dd a J)) ∗
    walDanglingValid γ.cl (γ.snapLoc id) Hs ∗
    (if o then bkOpenRow γ ρo γm γf a.R J i0 else bkImgRow a.R J i0 Dn ∗ srvKBW γ ρo γm γf Dn Dn))

/-- **The files lent to the restart crash contract** (§3.3): at every mask `E` containing the slot's name `Nk`,
the rows `Rows o` (`o`: the backend opened) can be taken, and are put back in the same atomic step, the backend
never closing again (`o → o'`). In use, `Nk = srvKeepN` and `Rows = srvKeepRF …` (the slot's invariant, opened
with `notCrashed`); the graceful instance is exclusive ownership under a fresh invariant. -/
def srvFilesLent (Nk : Namespace) (Rows : Bool → IProp GF) : IProp GF :=
  iprop(□ ∀ E : CoPset, ⌜(↑Nk : CoPset) ⊆ E⌝ -∗ |={E, E \ ↑Nk}=> ∃ o : Bool, Rows o ∗
    ∀ o' : Bool, ⌜o = true → o' = true⌝ -∗ Rows o' ={E \ ↑Nk, E}=∗ True)

end slot

end crashK
end EtcdGrove
end Perennial
