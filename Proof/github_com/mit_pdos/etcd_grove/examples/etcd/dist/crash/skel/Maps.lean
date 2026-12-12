/- Lean-first (no Rocq counterpart).

**The maps of the skeleton's concrete abstract states into K1, and K1's parameters** (milestone 1, K3 rows B1, B7,
B8, B9; etcd-grove-d4 hSC, 2026-12-11; `notes/crash-dev/obligations.md`). `skelK cl : SkelK GF` is the skeleton's view
of K1 (`skel/MemberU.lean`) for the cluster `cl`:

* `skelP` (B1): K1's `Params`. **Milestone 1's minimal realization**: entries are raft's committed-log entries
  (`LogEntry`), the WAL's metadata `wal.Create`'s bytes (`WalMeta`), but the key-value image and the ConfState are
  `Unit` (≈ is `True`, apply and every writer outside it leave the image as it is). The boot-only program never
  applies an entry (`bootstrap.go:52-158` and `newRaftNode`, no `raft.go:240` apply), so I-B/I-L's content beyond the
  consistent index is never read: every K1 law of the parameters (`kvEq_apply`, `sessions_zero`, `compactStep_eq`,
  `createMeta_eq`, rows B2-B6) holds trivially. **Milestone 2 replaces `KV`, `kv0`, `applyE`, `kvEq`, `Conf`,
  `confAt`, `sessions`, `compactStep`, `createMeta`** by the real image (`srvImageOn`/`mvccImage`, design §4) and
  proves B2-B6; `dataOf`'s `kv`/`conf` then read the backend's buckets.
* `walOf` (B7, `αw`): the real WAL state (`Robust.WalAbs`) mapped constructor for constructor, each read-back state
  through `rsOf`; it commutes with the crash (`walOf_crash`) and maps unborn to unborn (`walOf_hist_nil`).
* `dataAOf` (B8, `αd`): the data directory pointwise through `dataOf` (the consistent index the meta bucket stores,
  `schema/cindex.go:97-101`; `metaIdx` is `bkImage.metaIdxOf`'s text); laws for `DA.removed`, `openStep` (`DA.fresh`'s: `skel/MapsLaws.lean`).
* `skelClb cl` (B9, `Clb`): raft's `isCommittedLogLb cl` (persistent, timeless; B10 `Clb_cmp.law` is
  `isCommittedLogLb_agree`).

Defs tier: definitions and pure lemmas. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.WalLive
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.BootOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCindex
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Model2

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (WalAbs WalMeta walAbsCrash)

section pure
variable [GooseExts]

/-! ## B1: K1's parameters (milestone 1's minimal realization) -/

/-- **K1's parameters for milestone 1** (B1; I-B, I-L, I-M with the image abstracted away): entries are raft's
committed-log entries (`LogEntry`, raft's client view: `isCommittedLogLb`), the WAL's metadata is `wal.Create`'s
`metadata` bytes (`wal.go:131`, `WalMeta`); the key-value image and the ConfState are `Unit`. The boot-only program
applies no entry (the apply is the server's run, `raft.go:240`, `server.go:1930`, which it does not start), and every
backend it holds is at index 0 (`bootStage`: `bootstrap.go:322-345`, `schema/cindex.go:71-74` never stores index 0),
so the image's content beyond the consistent index is not read. The key-value "image" is the one proposition I-F
reads of it (D3-13, 2026-12-11): whether the backend is a pre-`Create` image (`bkPreImageU`: `∅` or the meta
bucket alone, `bootstrap.go:322-345`), so `KV := Prop`, `preKV` the proposition itself, ≈ still `True`. Milestone 2
replaces the image fields (rows B2-B6). -/
def skelP : Skel.Model.Params where
  Ent := LogEntry
  KV := Prop
  Conf := Unit
  Md := WalMeta
  kv0 := True
  applyE := fun _ _ => False
  kvEq := fun _ _ => True
  kvEq_refl := fun _ => trivial
  kvEq_symm := fun _ _ _ => trivial
  kvEq_trans := fun _ _ _ _ _ => trivial
  kvEq_apply := fun _ _ _ _ => trivial
  confAt := fun _ => ()
  sessions := fun _ => 1
  sessions_zero := fun _ _ _ => trivial
  compactStep := fun _ _ => True
  compactStep_eq := fun _ _ _ => trivial
  createMeta := id
  createMeta_eq := fun _ => trivial
  preKV := fun p => p
  preKV_eq := fun _ _ => trivial

/-! ## B7: `αw` -/

/-- **A snapshot's configuration in K1's terms** (B7; raftpb's `ConfState`, the ids as numbers). -/
def confOf (cs : ConfStateM) : Skel.Model.RSConf where
  voters := cs.Voters'.map uint.nat
  learners := cs.Learners'.map uint.nat
  votersOut := cs.VotersOutgoing'.map uint.nat
  learnersNext := cs.LearnersNext'.map uint.nat
  autoLeave := cs.AutoLeave'

/-- **What a restart reads back, in K1's terms** (B7; I-R/I-W; `bootstrap.go:513-554, 847-886`, `wal.go:414-561`
`ReadAll`, `bootstrap.go:918-927` `MemoryStorage`): the WAL is opened at its snapshot record, the base of the
read-back contents (`σ.b`, its term, the snapshot's configuration); the stored hard state (term, vote, commit; the WAL's
records have `σ.b ≤ σ.commit`, `walReadFacts`, so raft restarts at this commit, the fork's `newRaft` raise being a
no-op there); the entry at index `k` is the stored one above the base, as the client sees it
(`LogEntry.ofEntryM`). The snapshot records held (`recs`) are only the one opened at: `StorContents` keeps no other
(milestone 2, I-S: the WAL's other records, `wal.go:1031-1140`, `walSnapDur`, enter with the live representation).
(2026-12-11, coordinator's ruling 2: the hard state and the snapshot's term and configuration kept, so that `rsOf` is
injective on the WAL's read-backs, `rsOf_inj`.) -/
def rsOf (σ : StorContents) : Skel.Model.RS skelP where
  snapIdx := σ.b
  snapTerm := uint.nat σ.base.term'
  snapConf := σ.snap.map (fun s => confOf s.Metadata'.ConfState')
  recs := [σ.b]
  term := uint.nat σ.hs.Term'
  vote := uint.nat σ.hs.Vote'
  commit := σ.commit
  ent := fun k => if σ.b < k then (σ.ents[k - σ.b - 1]?).map LogEntry.ofEntryM else .none

/-- **A blank read-back state is the fresh one** (ledger 2026-12-11, "K1 reads an all-blank WAL history as fresh"): the
records whose image is blank (no snapshot, no hard state, no entry) are `walFresh`. -/
theorem rsOf_blank {σ : StorContents} (h : Skel.Model.RS.blank skelP (rsOf σ)) : σ = walFresh := by
  obtain ⟨h1, h2, h3, -, h5, h6, h7, h8⟩ := h
  have hes : σ.ents = [] := by
    have e1 := h8 (σ.b + 1)
    cases hc : σ.ents with
    | nil => rfl
    | cons e es =>
      simp [rsOf, hc] at e1
      exact absurd e1 (by simp [Option.map])
  obtain ⟨⟨t, v, c⟩, sn, ⟨bt, bi⟩, es⟩ := σ
  simp only [rsOf, StorContents.b, StorContents.commit, Option.map_eq_none_iff] at h1 h2 h3 h5 h6 h7 hes
  subst h3 hes
  have : t = W64 0 := by word
  have : v = W64 0 := by word
  have : c = W64 0 := by word
  have : bt = W64 0 := by word
  have : bi = W64 0 := by word
  subst_vars
  rfl

/-- **`αw`: the WAL directory's abstract state in K1's terms** (B7; I-W; `R/Abs.lean`'s `WalAbs`, `wal.go:102-283`):
constructor for constructor, the metadata as it is, each read-back state through `rsOf`, the sync mark as it is. -/
def walOf : WalAbs → Skel.Model.WalAbsG skelP.Md (Skel.Model.RS skelP)
  | .none => .none
  | .made md H m => .made md (H.map rsOf) m

@[simp] theorem walOf_none : walOf .none = .none := rfl

@[simp] theorem walOf_made (md : WalMeta) (H : List StorContents) (m : Nat) :
    walOf (.made md H m) = .made md (H.map rsOf) m := rfl

/-- `αw` is unborn exactly where the real state is (B7, "unborn ↦ unborn"; I-F). -/
theorem walOf_eq_none {w : WalAbs} : walOf w = .none ↔ w = .none := by
  cases w with
  | none => exact ⟨(fun _ => rfl), (fun _ => rfl)⟩
  | made md H m => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩

theorem walOf_eq_made_nil {w : WalAbs} {md : WalMeta} {m : Nat} :
    walOf w = .made md [] m ↔ w = .made md [] m := by
  cases w with
  | none => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | made md' H m' =>
    constructor
    · intro h
      injection h with h1 h2 h3
      subst h1 h3
      rw [List.map_eq_nil_iff] at h2
      subst h2; rfl
    · intro h
      injection h with h1 h2 h3
      subst h1 h2 h3; rfl

/-- **No `Save` in K1's terms is no `Save` in the real state** (B7; I-F: `ImgR.bootOnly`'s `RestW` premise). -/
theorem walOf_hist_nil {w : WalAbs} :
    Skel.Model.hist (walOf w) = [] ↔ (w = .none ∨ ∃ md m, w = .made md [] m) := by
  cases w with
  | none => exact ⟨(fun _ => .inl rfl), (fun _ => rfl)⟩
  | made md H m =>
    show H.map rsOf = [] ↔ _
    rw [List.map_eq_nil_iff]
    constructor
    · rintro rfl; exact .inr ⟨md, m, rfl⟩
    · rintro (h | ⟨md', m', h⟩)
      · exact nomatch h
      · injection h with _ h2 _

/-- **`αw` commutes with the crash** (B7; I-W: `wal.go:1521-1533`, a synced prefix survives). -/
theorem walOf_crash {w w' : WalAbs} (h : walAbsCrash w w') : Skel.Model.walAbsCrashG (walOf w) (walOf w') := by
  cases w with
  | none => cases h; rfl
  | made md H m =>
    obtain ⟨j, hm, hj, rfl⟩ := h
    exact ⟨j, hm, by simpa using hj, by simp [List.map_take]⟩

/-! ## B8: `αd` -/

/-- **The consistent index a backend stores** (B8; I-B: `schema/cindex.go:97-101` writes it big-endian under `meta`'s
`consistent_index`, `UnsafeReadConsistentIndex` reads it; `0` when absent). The text of `bkImage.metaIdxOf`
(`dist/crash/BackendKeep.lean`), restated so that the maps import no overlay. -/
def metaIdx (D : backend.Data) : w64 :=
  match backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes with
  | .none => W64 0
  | .some v => beToU64 (v.take 8)

/-- **A backend's data in K1's terms** (B8; I-B: `hooks.go:45-61`, `cindex.go:92-99`): its stored consistent index;
milestone 1's image is whether it is a pre-`Create` image (I-F, D3-13: `bkPreImageU`, `bootstrap.go:322-345`),
its ConfState `Unit` (B1). -/
def dataOf (D : backend.Data) : Skel.Model.Data skelP := ⟨uint.nat (metaIdx D), bkPreImageU D, ()⟩

/-- **`αd`: the data directory's abstract state in K1's terms** (B8; I-B, I-S; `bootstrap.go:302-345`,
`tx.go:615-624`, `snap/db.go:39-80`, `backend.go:66-79`): every backend held, pending or received through `dataOf`, the
rename and the provenance as they are. -/
def dataAOf (d : DA) : Skel.Model.DataAbs skelP :=
  ⟨d.db.map dataOf, d.pend.map dataOf, fun j => (d.snaps.lookup j).map dataOf, d.ren, d.prov⟩

@[simp] theorem dataAOf_db (d : DA) : (dataAOf d).db = d.db.map dataOf := rfl
@[simp] theorem dataAOf_pend (d : DA) : (dataAOf d).pend = d.pend.map dataOf := rfl
@[simp] theorem dataAOf_snaps (d : DA) (j : Nat) : (dataAOf d).snaps j = (d.snaps.lookup j).map dataOf := rfl
@[simp] theorem dataAOf_ren (d : DA) : (dataAOf d).ren = d.ren := rfl
@[simp] theorem dataAOf_prov (d : DA) : (dataAOf d).prov = d.prov := rfl

/-- The empty backend stores no index (B8; `schema/cindex.go:71-74`). -/
theorem metaIdx_empty : metaIdx (∅ : backend.Data) = W64 0 := by
  unfold metaIdx; simp [backend.dget]

/-- **A boot stage in K1's terms is a backend at stored index 0** (B8; I-F, Img (c): with milestone 1's `Unit` image,
K1's `bootStage` is the consistent index alone). -/
theorem bootStage_dataOf {D : backend.Data} :
    Skel.Model.bootStage skelP (dataOf D) ↔ uint.nat (metaIdx D) = 0 := by
  simp [Skel.Model.bootStage, dataOf, skelP]

/-- The empty backend is a boot stage (B8; `bootstrap.go:333-337`, `openStep`). -/
theorem bootStage_dataOf_empty : Skel.Model.bootStage skelP (dataOf (∅ : backend.Data)) := by
  rw [bootStage_dataOf, metaIdx_empty]; rfl

/-- **I-F's pre-`Create` class through `dataOf` is `bkPreImage`** (B8, D3-13; `bootstrap.go:322-345`): what the
low-level `bootstrapBackend.spec`'s first-start arm needs (`bkPreImageU`, `BootLeft.lean`'s `bkPreImage` by `rfl`). -/
theorem preCreate_dataOf {D : backend.Data} (h : Skel.Model.preCreate skelP (dataOf D)) : bkPreImageU D :=
  h.2

/-- The empty backend is pre-`Create` (B8, I-F; `bootstrap.go:333-337`, `openStep`). -/
theorem preCreate_dataOf_empty : Skel.Model.preCreate skelP (dataOf (∅ : backend.Data)) :=
  ⟨by simp [dataOf, metaIdx_empty], Or.inl rfl⟩

/-- The backends `αd` holds are `dataOf` of the real ones (B8). -/
theorem durOut_dataAOf {d : DA} {D : Skel.Model.Data skelP} :
    Skel.Model.durOut skelP (dataAOf d) D ↔ ∃ D0, (d.db = .some D0 ∨ d.pend = .some D0) ∧ D = dataOf D0 := by
  simp only [Skel.Model.durOut, dataAOf_db, dataAOf_pend, Option.map_eq_some_iff]
  constructor
  · rintro (⟨D0, h, rfl⟩ | ⟨D0, h, rfl⟩)
    · exact ⟨D0, .inl h, rfl⟩
    · exact ⟨D0, .inr h, rfl⟩
  · rintro ⟨D0, h | h, rfl⟩
    · exact .inl ⟨D0, h, rfl⟩
    · exact .inr ⟨D0, h, rfl⟩

/-- `removeBackendDurably`'s result holds no backend (B8, the `removed` law; `bootstrap.go:302-320`). -/
theorem dataAOf_removed (d : DA) :
    dataAOf (DA.removed d) = { dataAOf d with db := .none, pend := .none, ren := .none, prov := .none } := rfl

/-- `bootstrapBackend`'s step (B8, the `openStep` law; `bootstrap.go:322-345`): a missing backend becomes `dataOf ∅`,
a boot stage; an existing one stays. -/
theorem dataAOf_openStep (d : DA) :
    dataAOf (openStep d) = match d.db with
      | .none => { dataAOf d with db := .some (dataOf ∅) }
      | .some _ => dataAOf d := by
  unfold openStep; cases d.db <;> rfl

end pure

/-! ## B9: `Clb`, and `skelK` -/

section clb
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

set_option warn.classDefReducibility false in
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The committed-log lower bound in K1's terms** (B9; I-R: raft's `isCommittedLogLb`, `InvNode.lean:106`; raft
`log.go`'s committed prefix only grows), over the cluster `cl`. -/
def skelClb (cl : Cluster) (C : List LogEntry) : IProp GF := isCommittedLogLb (GF := GF) cl C

instance skelClb_persistent (cl : Cluster) (C : List LogEntry) : Persistent (skelClb (GF := GF) cl C) := by
  unfold skelClb; infer_instance

instance skelClb_timeless (cl : Cluster) (C : List LogEntry) : Timeless (skelClb (GF := GF) cl C) := by
  unfold skelClb; infer_instance

/-- **The skeleton's view of K1 for the cluster `cl`** (B1, B7, B8, B9). -/
def skelK (cl : Cluster) : SkelK GF where
  P := skelP
  αw := walOf
  αd := dataAOf
  Clb := skelClb cl
  Clb_persistent := fun C => skelClb_persistent cl C
  Clb_timeless := fun C => skelClb_timeless cl C

@[simp] theorem skelK_P (cl : Cluster) : (skelK (GF := GF) cl).P = skelP := rfl
@[simp] theorem skelK_αw (cl : Cluster) : (skelK (GF := GF) cl).αw = walOf := rfl
@[simp] theorem skelK_αd (cl : Cluster) : (skelK (GF := GF) cl).αd = dataAOf := rfl

/-- The empty committed log is a lower bound (B9; for `FreshSpecs.first`'s `Clb []`). -/
theorem skelClb_nil (cl : Cluster) : ⊢ (skelK (GF := GF) cl).Clb [] := by
  show ⊢ skelClb cl []
  unfold skelClb; exact isCommittedLogLb_nil cl

/-- **B10: two lower bounds are comparable** (`Clb_cmp.law`; raft's `isCommittedLogLb_agree`). -/
theorem skelK_Clb_cmp (cl : Cluster) : Clb_cmp.law (skelK (GF := GF) cl).P (skelK (GF := GF) cl).Clb := by
  intro C1 C2
  show ⊢ skelClb cl C1 -∗ skelClb cl C2 -∗ _
  unfold skelClb
  iintro H1 H2
  icases isCommittedLogLb_agree cl C1 C2 $$ [H1 H2] with %h
  · iframe H1 H2
  ipureintro; exact h

end clb

end Skel
end etcd_dist
end EtcdGrove
end Perennial
