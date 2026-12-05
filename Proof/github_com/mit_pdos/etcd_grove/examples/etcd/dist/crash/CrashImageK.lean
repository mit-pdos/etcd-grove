/- Lean-first (no Rocq counterpart).

# B4-R stage R1: the restart image in keep form (drafts; `notes/etcd-crash-b4r.md` §3, §R1)

Draft texts (defs tier, nothing here is used yet) of design (d), and the four checks of §R1:

* `memberRestartK`: `memberRestart` over `srvCrashImageK` (the keep-form rows `walImgRow`, `bkImgRow`,
  `srvCrashImageAtK`, `srvFilesLent`, ... are etcdserver's, `InvCrashImage.lean`, since 2026-12-05);
* `srvKBW`, `srvKBWF`, `srvKeepRF`: the slot's `.restart false b` contents (witness-free payload; R4 point 1: the rows
  over outer binders, lent, `srvKeepRF_lends`);
* checks c1 (`imageRestAt_putRT`, `imageOk_putRT`, `metaTermOf_putRT`, `v3ConfStateIs_putRT`), c2
  (`walFilesFactsC_restartHist`), c3 (`srvKeepN_*` disjointness). c4 is a negative answer, in the note.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.BackendKeep
public import Proof.go_etcd_io.etcd.server.v3.storage.WalHistLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.BatchLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.SnapImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvFilesLent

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
theorem v3ConfStateIs_putRT [GooseExts] {D : Data} {v : GoString} {cs : ConfStateM} :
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

-- `srvCrashRowsK`, `walImgRow`, `bkNameF`, `bkImgRow`, `srvCrashImageAtK`, `srvCrashImageK`: moved to etcdserver's
-- `InvCrashImage.lean` (2026-12-05, the one-spec plan), with `bkRenNameF` (check c4's fix) and `srvFilesLent`.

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

/-- `srvKB_at` for the witness-free payload: the payload at `(Dl, Dn)` is the payload at `(D, D)` for either. -/
theorem srvKBW_at (γ : SrvRaft) (ρo : ReqNames) (γm γf : GName) (Dl Dn D : Data) (hD : D = Dl ∨ D = Dn) :
    srvKBW (GF := GF) γ ρo γm γf Dl Dn ⊢ srvKBW γ ρo γm γf D D := by
  unfold srvKBW bkPayload
  iintro ⟨⟨#Hl, #Hn⟩, ⟨%c, Ha, %hc⟩, ⟨%f, Hfa, %hf⟩⟩
  rcases hD with rfl | rfl
  · iframe Hl
    isplitr [Hfa]
    · iexists c; iframe Ha; ipureintro; omega
    · iexists f; iframe Hfa; ipureintro; omega
  · iframe Hn
    isplitr [Hfa]
    · iexists c; iframe Ha; ipureintro; omega
    · iexists f; iframe Hfa; ipureintro; omega

/-- **The payload at the floor `D0`** (R4 point 4, `KBStep.lean`; moved here with point 1, the slot's open row passes
it): `srvKBW`'s, with the counters bounded by `D0`'s meta index and every data it names at an index at least
`D0`'s. -/
def srvKBWF (γ : SrvRaft) (ρo : ReqNames) (γm γf : GName) (D0 Dl Dn : Data) : IProp GF :=
  iprop(bkPayload γ ρo Dl Dn ∗
    ⌜uint.nat (metaIdxOf D0) ≤ uint.nat (metaIdxOf Dl) ∧ uint.nat (metaIdxOf D0) ≤ uint.nat (metaIdxOf Dn)⌝ ∗
    (∃ c : Nat, monoNatAuthOwn γm 1 c ∗ ⌜c ≤ uint.nat (metaIdxOf D0) + 1⌝) ∗
    (∃ f : Nat, monoNatAuthOwn γf 1 f ∗ ⌜f ≤ uint.nat (metaIdxOf D0)⌝))

/-- The floored payload is `srvKBW`'s (what the crash lemma reads). -/
theorem srvKBWF_srvKBW (γ : SrvRaft) (ρo : ReqNames) (γm γf : GName) (D0 Dl Dn : Data) :
    srvKBWF (GF := GF) γ ρo γm γf D0 Dl Dn ⊢ srvKBW γ ρo γm γf Dl Dn := by
  unfold srvKBWF srvKBW
  iintro ⟨Hp, %hD, ⟨%c, Hc, %hc⟩, ⟨%f, Hf, %hf⟩⟩
  iframe Hp
  isplitl [Hc]
  · iexists c; iframe Hc; ipureintro; omega
  · iexists f; iframe Hf; ipureintro; omega

/-- At the opening data the floored payload is `srvKBW`'s at `(D0, D0)`. -/
theorem srvKBWF_open (γ : SrvRaft) (ρo : ReqNames) (γm γf : GName) (D0 : Data) :
    srvKBW (GF := GF) γ ρo γm γf D0 D0 ⊢ srvKBWF γ ρo γm γf D0 D0 D0 := by
  unfold srvKBWF srvKBW
  iintro ⟨Hp, ⟨%c, Hc, %hc⟩, ⟨%f, Hf, %hf⟩⟩
  iframe Hp
  isplitr
  · ipureintro; omega
  isplitl [Hc]
  · iexists c; iframe Hc; ipureintro; omega
  · iexists f; iframe Hf; ipureintro; omega

/-- **The closed payload's timeless part at `D`**: the two counters (`srvKBW D D` is `bkPayload D D` beside it,
`srvKBW_split`). -/
def srvKBC (γm γf : GName) (D : Data) : IProp GF :=
  iprop((∃ c : Nat, monoNatAuthOwn γm 1 c ∗ ⌜c ≤ uint.nat (metaIdxOf D) + 1⌝) ∗
    (∃ f : Nat, monoNatAuthOwn γf 1 f ∗ ⌜f ≤ uint.nat (metaIdxOf D)⌝))

instance srvKBC_timeless (γm γf : GName) (D : Data) : Timeless (srvKBC (GF := GF) γm γf D) := by
  unfold srvKBC; infer_instance

/-- `srvKBW` at `(D, D)` is its images and its counters. -/
theorem srvKBW_split (γ : SrvRaft) (ρo : ReqNames) (γm γf : GName) (D : Data) :
    srvKBW (GF := GF) γ ρo γm γf D D ⊣⊢ bkPayload γ ρo D D ∗ srvKBC γm γf D := by
  unfold srvKBW srvKBC
  constructor
  · iintro ⟨Hp, ⟨%c, Hc, %hc⟩, ⟨%f, Hf, %hf⟩⟩
    iframe Hp
    isplitl [Hc]
    · iexists c; iframe Hc; ipureintro; exact hc.1
    · iexists f; iframe Hf; ipureintro; exact hf.1
  · iintro ⟨Hp, ⟨%c, Hc, %hc⟩, ⟨%f, Hf, %hf⟩⟩
    iframe Hp
    isplitl [Hc]
    · iexists c; iframe Hc; ipureintro; exact ⟨hc, hc⟩
    · iexists f; iframe Hf; ipureintro; exact ⟨hf, hf⟩

/-- **What the slot's `.restart false _` arm holds beside the rows** (every phase): raft's state `Sr` with the vacancy's
crash token, the snapshot directory's keep at the member's names `γd'` and the removal counter `B.γm`, the key at
`(B.ρo, B.γm, B.Dn)` in both backend phases, the image's persistent rows at `(B.σ, i, A, B.Dn, m)`, the restart's facts
at the writer (gap 1), the WAL snapshot's durability at the snapshot hook `srvSnapSd γd' B.γf` (gap 2), the snapshot
directory's geometry (gap 5), the WAL directory's place and the area's pure facts (lifted out of the WAL row), and the
dangling snapshots' validity at the files' history. -/
def srvKeepRest (γ : SrvRaft) (id : w64) (dd : GoString) (Sr : RaftState) (kr : SrvKeepKey GF) (B : SrvRowsB GF) :
    IProp GF :=
  iprop(∃ (γd' : GName) (i : w64) (A : List EntryModel) (m : Membership),
    ⌜γ.snapLoc id = some γd' ∧ ∀ b, srvKeyAt kr (.restart false b) B.ρo B.γm B.Dn⌝ ∗
    raftState γ.cl id Sr ∗ (∃ x, nodeCrashTok γ.cl id x) ∗
    snapDirKeep (config.snapDirOf dd) γd' (srvImageM γ.authOn γ) (fun j => monoNatLbOwn B.γm (uint.nat j + 1)) ∗
    ⌜B.ρo.rd.raft.raft = γ ∧ uint.Z i = uint.Z B.ρo.rd.raft.ai0 + A.length ∧
      imageRestAt B.ρo.rd.kv γ.boot i (B.ρo.rd.raft.pre ++ A) B.Dn⌝ ∗
    srvRLogLb B.ρo.rd.raft A ∗ confAt γ.cl (uint.nat i) m ∗ wal.crashImageR γ.cl Sr B.σ ∗
    etcdstart.memberRestartFacts γ B.ρo id ∗ walSnapDur (srvSnapSd γd' B.γf) B.σ ∗
    ⌜config.snapDirOf dd = joinPath dd [go!"member", go!"snap"] ∧
      ∀ j, PathFits (snap.snapDBPath (config.snapDirOf dd) j)⌝ ∗
    ⌜B.a.dir = srvWalDirOf dd ∧ walAreaFacts B.a⌝ ∗
    walDanglingValid γ.cl (γ.snapLoc id) B.Hs)

/-- **The slot's `.restart false b` contents** (draft of `srvKeepAt`'s arm; R4 point 1, 2026-12-05,
`srvArmLends_template`'s shape): at some rows' phase `o` whose slot phase is `.restart false b`, the slot's half of
the rows' phase variable `γp` (code holds the other, `srvFilesLent_keep`'s witness), the rows of phase `o` over the
outer binders `B` (`srvRowsT`, timeless: the WAL row `walFilesK`/the open WAL's history with the area's crash token,
the backend row settled with the payload's counters `srvKBC`, the credits and `token B.γt`, or opened), their
persistent part (`srvRowsP`: the area's invariant, the durable spine, the shared mode, and settled the payload's images
`bkPayload`, opened the open's record over the floored payload `srvKBWF … B.Dn`, point 4), and the rest
(`srvKeepRest`). It lends its rows (`srvKeepRF_lends`). The code-held files part (`walFilesH`) and the area's share are
not in the slot. (Until R4 point 1: the rows' binders were existential here, the WAL row was `walImgRow` with the share,
and the backend row `if o then bkOpenRow … (srvKBW …) else bkImgRow … ∗ srvKBW … Dn Dn ∗ £ 1 ∗ £ 1`; the rows convert
to those, `srvWalRow_files`, `srvBkRow_settled`, `srvBkRow_open0`, `srvKBW_split`.) -/
def srvKeepRF (γ : SrvRaft) (id : w64) (dd : GoString) (Sr : RaftState) (kr : SrvKeepKey GF) (γp : GName)
    (B : SrvRowsB GF) (b : Bool) : IProp GF :=
  iprop(∃ o : RowPh, ⌜o.slotPh = .restart false b⌝ ∗ ghostVar γp (1 : Qp).half o ∗
    srvRowsT id B (srvKBC B.γm B.γf B.Dn) o ∗
    □ srvRowsP dd B (bkPayload γ B.ρo B.Dn B.Dn) (srvKBWF γ B.ρo B.γm B.γf B.Dn) o ∗
    srvKeepRest γ id dd Sr kr B)

/-- **The arm lends its rows** (R4 point 1): any slot arm whose `.restart false b` arm is `srvKeepRF … b` (`srvKeepAt`
once etcd-grove-03 wires it, by `rfl`) meets `srvArmLends` at the rows' phase name `γp`, the slot phase `RowPh.slotPh`
and the rows over `B`: so the slot is a `srvFilesLent srvKeepN` of these rows (`srvFilesLent_keep`). -/
theorem srvKeepRF_lends (γ : SrvRaft) (id : w64) (dd : GoString) (Sr : RaftState) (kr : SrvKeepKey GF) (γp : GName)
    (B : SrvRowsB GF) (Arm : SrvKeepPh → IProp GF)
    (hArm : ∀ b, Arm (.restart false b) = srvKeepRF γ id dd Sr kr γp B b) :
    srvArmLends Arm RowPh.slotPh γp (srvRowsT id B (srvKBC B.γm B.γf B.Dn))
      (srvRowsP dd B (bkPayload γ B.ρo B.Dn B.Dn) (srvKBWF γ B.ρo B.γm B.γf B.Dn)) := by
  refine srvArmLends_congr _ Arm _ _ _ _ (fun o => ?_)
    (srvArmLends_template (GF := GF) RowPh.slotPh γp (srvRowsT id B (srvKBC B.γm B.γf B.Dn))
      (srvRowsP dd B (bkPayload γ B.ρo B.Dn B.Dn) (srvKBWF γ B.ρo B.γm B.γf B.Dn)) (srvKeepRest γ id dd Sr kr B))
  show _ = Arm (SrvKeepPh.restart false o.b.opened)
  rw [hArm]; rfl

end slot

/-! ## R5: what a crash leaves of the backend row's open and renamed phases -/

section crashRows

/-- What a region concludes of a crash (two claims, one name each) meets `CrashLeaves2`. -/
theorem crashLeaves2_entry [GooseExts] {h h' : NamesH} {j j' : Ino} {b b' : GoString}
    {P : Option Fs.Node → Option Fs.Node → Prop} {n : Nat} {m' : Tree}
    (hc : CrashLeaves2 h h' j j' b b' P n)
    (hr : RegionCrashed [(j, .only [b], h), (j', .only [b'], h')] n m') :
    P (m'.entry j b) (m'.entry j' b') := by
  obtain ⟨K, -, hK, hv⟩ := hr
  have hm1 : ((j, .only [b], h) : Claim) ∈ [(j, .only [b], h), (j', .only [b'], h')] := by simp
  have hm2 : ((j', .only [b'], h') : Claim) ∈ [(j, .only [b], h), (j', .only [b'], h')] := by simp
  have e1 := hv _ hm1 b (by simp [NameSet.Mem])
  have e2 := hv _ hm2 b' (by simp [NameSet.Mem])
  simp only at e1 e2
  rw [e1, e2]
  refine hc K (fun xe hxe hlt => ?_)
  rcases List.mem_append.1 hxe with hx | hx
  · exact hK _ hm1 xe.1 xe.2.1 xe.2.2 hx hlt
  · exact hK _ hm2 xe.1 xe.2.1 xe.2.2 hx hlt

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **What a crash left at two names** whose claims (`b` of `j`, `b'` of `j'`) the old generation `L` held, with
`nameCrash2` (`nameCrash_crash` for a pair): the two entries satisfying `P` jointly; the claims come back. -/
theorem nameCrash2_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino)
    (tt : Bool) (V' : Hist) (R : Roots) (j j' : Ino) (b b' : GoString) (dq dq' : DFrac) (h h' : NamesH)
    (P : Option Fs.Node → Option Fs.Node → Prop) (E : CoPset) (hE : ↑osShN ⊆ E) :
    ⊢ osSharedInv (L := L) R -∗ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗
      osNames (L := L) j (.only [b]) dq h -∗ osNames (L := L) j' (.only [b']) dq' h' -∗
      nameCrash2 (hG := ⟨G, L⟩) h h' j j' b b' P ={E}=∗
      ⌜P (V'.now.entry j b) (V'.now.entry j' b')⌝ ∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' ∗
      osNames (L := L) j (.only [b]) dq h ∗ osNames (L := L) j' (.only [b']) dq' h' := by
  unfold nameCrash2
  iintro #Hsi Hr Hn Hn' ⟨%n, #Hlb, %hc⟩
  imod crashRest_region' Q L L' D tt V' R [((j, .only [b], h), dq), ((j', .only [b'], h'), dq')] n E hE
      $$ Hsi Hr [Hn Hn'] Hlb with ⟨%hrc, Hr, Hcl⟩
  · iapply (osClaims_cons _ _ _).2
    isplitl [Hn]
    · iexact Hn
    unfold osClaims; iapply BigSepL.bigSepL_singleton.2; iexact Hn'
  icases (osClaims_cons _ _ _).1 $$ Hcl with ⟨Hn, Hcl⟩
  unfold osClaims
  icases BigSepL.bigSepL_singleton.1 $$ Hcl with Hn'
  imodintro
  iframe Hr Hn Hn'
  ipureintro
  exact crashLeaves2_entry hc hrc

/-- **What a crash leaves of the backend row's open phase** (B4-R R5; `memberBackendF_law_KeepB` over the open's
record instead of the commit invariant): the name `db`'s crash promise gives the crashed tree's entry (the file
`i0`); the row's credits and token give the record or the commit invariant it moved to (`bkRecAt_crash`), and bbolt's
crash (`backend.dbCrash`, under the crash premise `hQ`) or the settled file's (`fileHoldsMDurC_crash`) gives the file
at the new generation, settled, at a data `D'` the payload covers (`D' ∈ {Dl, Dn}` with `KB Dl Dn`: for the slot's
`srvKBW`, `srvKBW_at` reads it at `(D', D')`, whose `bkPayload` makes `D'` a committed image); the crash rest with
`i0` taken; back, the old generation's shared mode and its claim on `db` (at the row's fraction, (F)). -/
theorem bkOpenRow_crash {tt : Bool} (L L' : GooseLocalGS GF) (V' : Hist) (Q : OsState → OsState → Prop)
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (R : Roots) (J i0 : Ino) (D : Data)
    (KB : Data → Data → IProp GF) (Dx : List Ino) (hDx : ∀ i, V'.now.entry J go!"db" = some (.file i) → i ∉ Dx) :
    ⊢ bkOpenRow (hG := ⟨G, etcd_dist.atCtx L⟩) R J i0 D KB -∗ crashed (hC := L.goose_crashGS) -∗
      crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) Dx tt V' ={⊤}=∗
      ⌜V'.now.entry J go!"db" = some (.file i0)⌝ ∗
      (∃ D' Dl Dn : Data, ⌜D' = Dl ∨ D' = Dn⌝ ∗
        bbolt.fileHoldsMDurC (hG := ⟨G, etcd_dist.atCtx L'⟩) i0 D' ∗ KB Dl Dn) ∗
      crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) (i0 :: Dx) tt V' ∗
      osSharedInv (L := etcd_dist.atCtx L) R ∗
      ∃ (dq : DFrac) (h : NamesH), osNames (L := etcd_dist.atCtx L) J (.only [go!"db"]) dq h := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iintro Hk #Hcr Hrest
  iunfold bkOpenRow at Hk
  icases Hk with ⟨%hfs, ⟨%IC, %gic, %γt, %P, %W, %Pk, #Hrec, Htok⟩, Hlc1, Hlc2, Hdn⟩
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hfc⟩ := hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  isimp only [backend.onFs_some hfs', bkNameFQ] at Hdn
  icases Hdn with ⟨%r, #Hsh, %h, Hn, #Hnc⟩
  imod nameCrash_crash Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') Dx tt V' R J go!"db" (DFrac.own r) h
      (durNamed i0) ⊤ (by simp) $$ Hsh Hrest Hn Hnc with ⟨%hdb, Hrest, Hn⟩
  unfold durNamed at hdb
  imod bkRecAt_crash i0 D KB IC gic γt P W Pk $$ [Hrec Htok Hcr Hlc1 Hlc2] with Hbody
  · iframe Hrec Htok Hcr Hlc1 Hlc2
  icases Hbody with (⟨%γd, %Dl, %Dn, Hrec', HK⟩ | ⟨%Dl, %Dn, Hfd, HK⟩)
  · imod backend.dbCrash (S := Sf) (ok := Of) (has := Hf) Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') γd i0
        Dl Dn hQ Dx (hDx _ hdb) V' ⟨J, hdb⟩ ⊤ $$ Hrec' Hcr Hrest with ⟨%D', %hD', Hf', Hrest⟩
    imodintro
    isplitr; · ipureintro; exact hdb
    isplitl [Hf' HK]
    · iexists D', Dl, Dn; iframe Hf' HK; ipureintro; exact hD'
    iframe Hrest Hsh
    iexists _, h; iexact Hn
  · isimp only [dbFileDurC, backend.onFs_some hfs'] at Hfd
    icases fileHoldsMDurC_crash Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') Dx tt V' i0 (hDx _ hdb)
        ⟨J, go!"db", hdb⟩ Dn $$ Hrest Hfd with ⟨Hf', Hrest⟩
    imodintro
    isplitr; · ipureintro; exact hdb
    isplitl [Hf' HK]
    · iexists Dn, Dl, Dn; iframe Hf' HK; ipureintro; exact Or.inr rfl
    iframe Hrest Hsh
    iexists _, h; iexact Hn

/-- **What a crash leaves of the backend row's renamed phase** (B4-R R5, check c4): the joint promise of `db` and
`<j>.snap.db` (`nameCrash2_crash`) gives the old pair (`db` naming the old file `i0`) or the new (`db` naming the
snapshot's `is`); the file `db` names moves to the new generation, settled (`fileHoldsMDurC_crash`), at its data
(`D` or `Ds`), which the payload `KB D Ds` covers; the crash rest with that file taken; back, the old generation's
shared mode and the two claims (at the row's fractions, (F)). Old or new under `db`, never a mix. -/
theorem bkRenRow_crash {tt : Bool} (L L' : GooseLocalGS GF) (V' : Hist) (Q : OsState → OsState → Prop) (R : Roots)
    (J i0 is : Ino) (j : w64) (D Ds : Data) (KB : Data → Data → IProp GF) (Dx : List Ino) (hDx : ∀ i, V'.now.entry J go!"db" = some (.file i) → i ∉ Dx) :
    ⊢ bkRenRow (hG := ⟨G, etcd_dist.atCtx L⟩) R J i0 is j D Ds KB -∗
      crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) Dx tt V' ={⊤}=∗
      ∃ (i' : Ino) (D' Dl Dn : Data),
        ⌜V'.now.entry J go!"db" = some (.file i') ∧ (i' = i0 ∧ D' = D ∨ i' = is ∧ D' = Ds) ∧ (D' = Dl ∨ D' = Dn)⌝ ∗
        bbolt.fileHoldsMDurC (hG := ⟨G, etcd_dist.atCtx L'⟩) i' D' ∗ KB Dl Dn ∗
        crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) (i' :: Dx) tt V' ∗
        osSharedInv (L := etcd_dist.atCtx L) R ∗
        ∃ (dq dq' : DFrac) (h h' : NamesH), osNames (L := etcd_dist.atCtx L) J (.only [go!"db"]) dq h ∗
          osNames (L := etcd_dist.atCtx L) J (.only [snap.snapDBName j]) dq' h' := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iintro Hk Hrest
  iunfold bkRenRow at Hk
  icases Hk with ⟨%hfs, Hf0, Hfs, Hdn, HK⟩
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hfc⟩ := hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  isimp only [backend.onFs_some hfs', bkRenNameF] at Hf0 Hfs Hdn
  icases Hdn with ⟨#Hsh, %r, %r', %h, %h', Hn, Hn', #Hnc⟩
  imod nameCrash2_crash Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') Dx tt V' R J J go!"db" (snap.snapDBName j)
      (DFrac.own r) (DFrac.own r') h h' _ ⊤ (by simp) $$ Hsh Hrest Hn Hn' Hnc with ⟨%hdb, Hrest, Hn, Hn'⟩
  rcases hdb with ⟨hdb, -⟩ | ⟨hdb, -⟩
  · icases fileHoldsMDurC_crash Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') Dx tt V' i0 (hDx _ hdb)
        ⟨J, go!"db", hdb⟩ D $$ Hrest Hf0 with ⟨Hf', Hrest⟩
    imodintro
    iexists i0, D, D, Ds
    isplitr; · ipureintro; exact ⟨hdb, Or.inl ⟨rfl, rfl⟩, Or.inl rfl⟩
    iframe Hf' HK Hrest Hsh
    iexists _, _, h, h'; iframe Hn Hn'
  · icases fileHoldsMDurC_crash Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') Dx tt V' is (hDx _ hdb)
        ⟨J, go!"db", hdb⟩ Ds $$ Hrest Hfs with ⟨Hf', Hrest⟩
    imodintro
    iexists is, Ds, D, Ds
    isplitr; · ipureintro; exact ⟨hdb, Or.inr ⟨rfl, rfl⟩, Or.inr rfl⟩
    iframe Hf' HK Hrest Hsh
    iexists _, _, h, h'; iframe Hn Hn'

end crashRows

end crashK
end EtcdGrove
end Perennial
