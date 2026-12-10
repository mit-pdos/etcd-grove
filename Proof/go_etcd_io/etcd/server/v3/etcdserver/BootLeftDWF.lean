/- Lean-first (no Rocq counterpart).

**DRAFT: case (D)'s data side, well formed** (#85, F12 (D1), bdD3, 2026-12-10; for proving-2's D1 text, not adopted):
`memberAreasLeft`'s fourth case (`BootLeft.lean`: the named blank WAL whose files may hold a torn first `Save`,
`walAreaTornA`) has `dataAreaLeftA a d true`, whose `db` (`dbLeft … true`) may hold any data or an interrupted `init`.
Go's `haveWAL` path at (D) reads the backend (`bootstrap.go:308` `bootstrapBackend(cfg, true)`): it opens the database
and reads its meta keys (`:326` `ci.ConsistentIndex()`, `schema/cindex.go:39-51`: `binary.BigEndian.Uint64` panics on a
value shorter than 8 bytes), then checks them against the WAL (`recoverSnapshot`). `bootstrapBackend.specRestartAt`
(the proved restart arm, `bootstrapBackendRestartAt.lean`) asks of the backend exactly: its name holding a database `D`
(`backend.fileHolds`), `D`'s meta keys well formed at `m0` (`metaIs D m0`: each key absent or an 8-byte big-endian value),
and the stored pair `0` or committed (`⌜m0.1 = 0⌝ ∨ □ srvCIPair cl m0.1 m0.2`); at torn files (`nt = false`) also
`D ≠ ∅`. Its other reads (the `confState`, the buckets `Validate` and `recoverSnapshot` decode) are inside its proof,
which asks nothing more of `D`.

The draft, in the restart model's form (`InvCrashImage.lean`, `srvCrashImageAt`: `metaIs D (i, metaTermOf D)` and
`⌜i = 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)`):

* `bootLeft.dbWF cl D`: `D`'s meta keys well formed at a stored index `i` and its stored term, the pair `0` or committed;
* `bootLeft.dbLeftD cl i`: the file of inode `i` at `member/snap/db` a durable database holding such a `D` (no
  interrupted `init`: at (D) `NewServer`'s `bbolt.Open` finished `init`, with its `fsync`, before the raft loop's first
  `Save`, `server.go` `NewServer` → `bootstrap` → `bootstrapBackend` → `OpenBackend`);
* `snapLeftP`, `memberLeftP`, `dataLeftP`, `dataAreaLeftAP P a d`: `snapLeft`, `memberLeft`, `dataLeft`,
  `dataAreaLeftA` at `blank = true` with `dbLeft i true` replaced by any `P i` (the member and snapshot directories
  present: at `blank = true` their absent arms are `False`); `dataAreaLeftAD a d cl := dataAreaLeftAP (dbLeftD cl) a d`.
  `dataAreaLeftAP_left`: at a `P` below `dbLeft … true` it is `dataAreaLeftA a d true` (the draft narrows (D)).

**The bridge** `bootLeft.dWF.law`: (D)'s data side is the draft's. An open law, and false at the current text of
`memberAreasLeft` (whose (D) admits any `db`): what (D1) must settle. When (D)'s text becomes `dataAreaLeftAD` (with the
member's `cl` threaded to it) it is a theorem.

The states of the (D) data pipeline over the draft (`bootLeft.dataMemFP`, `dbSideFP`, `sFsnD`, `sFx0D`) and of all four
cases (`sFsnL`, `sFx0L`, `sFtL`) are here too. Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftStates

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **DRAFT: a well-formed backend database** (see the file header): its meta keys well formed at a stored index `i`
and its stored term (`metaIs`: each of `consistent_index` and `term` absent or an 8-byte big-endian value, what
`schema.UnsafeReadConsistentIndex` reads without panicking), the pair `0` or a committed entry's (`srvCIPair`). -/
def bootLeft.dbWF (cl : Cluster) (D : backend.Data) : IProp GF :=
  iprop(∃ i : w64, ⌜metaIs D (i, metaTermOf D)⌝ ∗ (⌜i = W64 0⌝ ∨ srvCIPair cl i (metaTermOf D)))

/-- The empty database is well formed (no meta keys: the pair `(0, 0)`). -/
theorem bootLeft.dbWF_empty (cl : Cluster) : ⊢ bootLeft.dbWF (GF := GF) cl ∅ := by
  unfold bootLeft.dbWF
  iexists W64 0
  isplitr
  · ipureintro
    have h0 : ∀ n k, backend.dget (∅ : backend.Data) n k = none := fun _ _ => rfl
    have ht : metaTermOf (∅ : backend.Data) = W64 0 := by unfold metaTermOf; rw [h0]
    rw [ht]
    exact ⟨by rw [h0]; rfl, by rw [h0]; rfl⟩
  ileft; ipureintro; rfl

section inst
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **DRAFT: `member/snap/db`'s file at (D)**: a durable database holding well-formed data (`bootLeft.dbWF`). -/
def bootLeft.dbLeftD (cl : Cluster) (i : Fs.Ino) : IProp GF :=
  iprop(∃ D : bbolt.Data, bbolt.fileHoldsMDur i D ∗ bootLeft.dbWF cl D)

/-- `snapLeft js hs true` with `db`'s file `P`. -/
def bootLeft.snapLeftP (P : Fs.Ino → IProp GF) (js : Fs.Ino) (hs : Fs.NamesH) : IProp GF :=
  iprop(⌜namesIn hs [go!".touch", go!"db"]⌝ ∗ touchLeft hs ∗
    (⌜hs.cur !! go!"db" = none⌝ ∨ ∃ i, ⌜hs.cur !! go!"db" = some (.file i)⌝ ∗ P i) ∗
    ⌜∀ (b : GoString) (K : Nat → Prop) (J' : Fs.Ino), (Fs.NameSet.except snap.snapDirNames).Mem b →
      hs.valAfter js K b ≠ some (.dir J')⌝ ∗
    ⌜∀ (b : GoString) (K : Nat → Prop), (Fs.NameSet.except snap.snapDirNames).Mem b →
      hs.valAfter js K b ≠ none → b.length ≤ 255⌝ ∗
    ⌜∀ (i : w64) (K : Nat → Prop), hs.valAfter js K (snap.snapDBName i) = none⌝)

/-- `memberLeft hm true` with `db`'s file `P` (`member/snap` present). -/
def bootLeft.memberLeftP (P : Fs.Ino → IProp GF) (hm : Fs.NamesH) : IProp GF :=
  iprop(⌜namesIn hm [go!".touch", go!"snap"]⌝ ∗ touchLeft hm ∗
    ∃ (js : Fs.Ino) (hs : Fs.NamesH), ⌜hm.cur !! go!"snap" = some (.dir js)⌝ ∗
      Fs.osNames js (.except []) (DFrac.own 1) hs ∗ bootLeft.snapLeftP P js hs)

/-- `dataLeft h true` with `db`'s file `P` (`member` present). -/
def bootLeft.dataLeftP (P : Fs.Ino → IProp GF) (h : Fs.NamesH) : IProp GF :=
  iprop(⌜namesIn h [go!".touch", go!"member"]⌝ ∗ touchLeft h ∗
    ∃ (jm : Fs.Ino) (hm : Fs.NamesH), ⌜h.cur !! go!"member" = some (.dir jm)⌝ ∗
      Fs.osNames jm (.except []) (DFrac.own 1) hm ∗ bootLeft.memberLeftP P hm)

theorem bootLeft.snapLeftP_left (P : Fs.Ino → IProp GF) (hP : ∀ i, P i ⊢ dbLeft i true) (js : Fs.Ino)
    (hs : Fs.NamesH) : bootLeft.snapLeftP P js hs ⊢ snapLeft js hs true := by
  unfold bootLeft.snapLeftP snapLeft
  iintro ⟨%h1, Ht, Hdb, %h2, %h3, %h4⟩
  iframe Ht
  isplitr [Hdb]
  · ipureintro; exact h1
  isplitl [Hdb]
  · icases Hdb with (%hn | ⟨%i, %hi, Hi⟩)
    · ileft; ipureintro; exact hn
    · iright; iexists i
      isplitr
      · ipureintro; exact hi
      iapply hP i $$ Hi
  ipureintro; exact ⟨h2, h3, h4⟩

theorem bootLeft.memberLeftP_left (P : Fs.Ino → IProp GF) (hP : ∀ i, P i ⊢ dbLeft i true) (hm : Fs.NamesH) :
    bootLeft.memberLeftP P hm ⊢ memberLeft hm true := by
  unfold bootLeft.memberLeftP memberLeft
  iintro ⟨%h1, Ht, %js, %hs, %hj, Hn, Hs⟩
  iframe Ht
  isplitr [Hn Hs]
  · ipureintro; exact h1
  iright
  iexists js, hs
  iframe Hn
  isplitr
  · ipureintro; exact hj
  iapply bootLeft.snapLeftP_left P hP $$ Hs

theorem bootLeft.dataLeftP_left (P : Fs.Ino → IProp GF) (hP : ∀ i, P i ⊢ dbLeft i true) (h : Fs.NamesH) :
    bootLeft.dataLeftP P h ⊢ dataLeft h true := by
  unfold bootLeft.dataLeftP dataLeft
  iintro ⟨%h1, Ht, %jm, %hm, %hj, Hn, Hm⟩
  iframe Ht
  isplitr [Hn Hm]
  · ipureintro; exact h1
  iright
  iexists jm, hm
  iframe Hn
  isplitr
  · ipureintro; exact hj
  iapply bootLeft.memberLeftP_left P hP $$ Hm

/-- The draft's file is a leftover of a first start after `wal.Create`. -/
theorem bootLeft.dbLeftD_left (cl : Cluster) (i : Fs.Ino) : bootLeft.dbLeftD (GF := GF) cl i ⊢ dbLeft i true := by
  unfold bootLeft.dbLeftD dbLeft
  iintro ⟨%D, Hf, -⟩
  iright; iright
  iexists D
  iframe Hf
  ipureintro; exact Or.inl rfl

/-- **The backend's name `sd/db` with `db`'s file `P`** (`bootLeft.dbSideF … true`'s text). -/
def bootLeft.dbSideFP (P : Fs.Ino → IProp GF) (sd : GoString) : IProp GF :=
  iprop(∃ (R : Fs.Roots) (dq : DFrac) (j : Fs.Ino) (qc : Qp) (h : Fs.NamesH),
    Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osPathS R sd dq j ∗ Fs.osCallPerm (Fs.callKey R sd) qc ∗
    Fs.osNames j (.only [go!"db"]) (DFrac.own 1) h ∗
    (⌜h.cur !! go!"db" = none⌝ ∨ ∃ i, ⌜h.cur !! go!"db" = some (.file i)⌝ ∗ P i))

theorem bootLeft.dbSideFP_left (P : Fs.Ino → IProp GF) (hP : ∀ i, P i ⊢ dbLeft i true) (sd : GoString) :
    bootLeft.dbSideFP P sd ⊢ bootLeft.dbSideF sd true := by
  unfold bootLeft.dbSideFP bootLeft.dbSideF
  iintro ⟨%R, %dq, %j, %qc, %h, Hi, Hs, Hp, Hc, Hn, Hdb⟩
  iexists R, dq, j, qc, h
  iframe Hi Hs Hp Hc Hn
  icases Hdb with (%hn | ⟨%i, %hi, Hx⟩)
  · ileft; ipureintro; exact hn
  · iright; iexists i
    isplitr
    · ipureintro; exact hi
    iapply hP i $$ Hx

/-- **The data directory after `TouchDirAll(d/member)` with `db`'s file `P`** (`bootLeft.dataMemF … true`'s text,
`member/snap` present). -/
def bootLeft.dataMemFP (P : Fs.Ino → IProp GF) (R : Fs.Roots) (r d : GoString) : IProp GF :=
  iprop(∃ (jd : Fs.Ino) (h : Fs.NamesH) (jm : Fs.Ino) (hm : Fs.NamesH),
    ⌜(d, jd) ∈ R ∧ d ≠ r ∧ cleanAbsPath d ∧ d.length < 4096 ∧ namesIn h [go!".touch", go!"member"] ∧
      h.cur !! go!"member" = some (.dir jm) ∧ namesIn hm [go!".touch", go!"snap"] ∧
      hm.cur !! go!".touch" = none⌝ ∗
    Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osAboveInv ∗ Fs.osPathS R d (DFrac.own 1) jd ∗
    Fs.osCallPerm (Fs.callKey R d) 1 ∗ Fs.osNames jd (.except []) (DFrac.own 1) h ∗ touchLeft h ∗
    Fs.osNames jm (.except []) (DFrac.own 1) hm ∗
    ∃ (js : Fs.Ino) (hs : Fs.NamesH), ⌜hm.cur !! go!"snap" = some (.dir js)⌝ ∗
      Fs.osNames js (.except []) (DFrac.own 1) hs ∗ bootLeft.snapLeftP P js hs)

end inst

/-- **The data directory `d` with (D)'s leftovers, `db`'s file `P`** (`dataAreaLeftA a d true`'s text). -/
def bootLeft.dataAreaLeftAP (P : Fs.Ino → IProp GF) (a : WalA GF) (d : GoString) : IProp GF :=
  iprop(∃ (jd : Fs.Ino) (h : Fs.NamesH),
    ⌜(d, jd) ∈ a.R ∧ d ≠ a.r ∧ cleanAbsPath d ∧ d.length < 4096⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has
     iprop(Fs.osInv ∗ Fs.osSharedInv a.R ∗ Fs.osAboveInv ∗ Fs.osPathS a.R d (DFrac.own 1) jd ∗
      Fs.osCallPerm (Fs.callKey a.R d) 1 ∗ Fs.osNames jd (.except []) (DFrac.own 1) h ∗ bootLeft.dataLeftP P h)))

/-- **DRAFT: the data directory `d` with (D)'s leftovers** (`dataAreaLeftA a d true` with `db` a well-formed
database, `bootLeft.dbLeftD`). -/
def bootLeft.dataAreaLeftAD (a : WalA GF) (d : GoString) (cl : Cluster) : IProp GF :=
  bootLeft.dataAreaLeftAP (letI := a.ext; letI := a.semOk; letI := a.has; bootLeft.dbLeftD cl) a d

/-- At a `P` below `dbLeft … true`, the data side is `dataAreaLeftA a d true`. -/
theorem bootLeft.dataAreaLeftAP_left (P : Fs.Ino → IProp GF) (a : WalA GF) (d : GoString)
    (hP : letI := a.ext; letI := a.semOk; letI := a.has; ∀ i, P i ⊢ dbLeft i true) :
    bootLeft.dataAreaLeftAP P a d ⊢ dataAreaLeftA a d true := by
  unfold bootLeft.dataAreaLeftAP dataAreaLeftA
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨%jd, %h, %hp, Hi, Hs, Ha, Hp, Hc, Hn, Hl⟩
  iexists jd, h
  iframe Hi Hs Ha Hp Hc Hn
  isplitr [Hl]
  · ipureintro; exact hp
  iapply bootLeft.dataLeftP_left P hP $$ Hl

/-- **The draft narrows (D)**: `dataAreaLeftAD a d cl ⊢ dataAreaLeftA a d true`. -/
theorem bootLeft.dataAreaLeftAD_left (a : WalA GF) (d : GoString) (cl : Cluster) :
    bootLeft.dataAreaLeftAD a d cl ⊢ dataAreaLeftA a d true :=
  bootLeft.dataAreaLeftAP_left _ a d (fun i => by
    letI := a.ext; letI := a.semOk; letI := a.has; exact bootLeft.dbLeftD_left cl i)

/-- **OPEN LAW (the bridge; what (D1) must settle)**: `memberAreasLeft`'s case (D) has the draft's data side, at the
member's cluster `cl`. False at the current text (whose (D) admits any `db`, `dbLeft … true`: a `consistent_index`
shorter than 8 bytes, on which Go panics, `schema/cindex.go:44`); a theorem once (D)'s data side is
`bootLeft.dataAreaLeftAD a d cl` (with `cl` threaded to `memberAreasLeft`). -/
abbrev bootLeft.dWF.law : Prop :=
  ∀ (cl : Cluster) (a : WalA GF) (d : GoString),
    walAreaTornA a (srvWalDirOf d) ∗ dataAreaLeftA a d true ⊢
      walAreaTornA a (srvWalDirOf d) ∗ bootLeft.dataAreaLeftAD a d cl

end defs

section states
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (D) **After `TouchDirAll(MemberDir())`, the snapshot's input** over the draft (`bootLeft.sFsn`'s). -/
def bootLeft.sFsnD (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (a : WalA GF) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has
  bootLeft.dataMemFP (bootLeft.dbLeftD cl) a.R a.r cfg.DataDir'

/-- (D) **After `bootstrapSnapshot`, the backend file's side** over the draft (`bootLeft.sFx0`'s). -/
def bootLeft.sFx0D (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (a : WalA GF) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has
  bootLeft.dbSideFP (bootLeft.dbLeftD cl) (config.snapDirOf cfg.DataDir')

/-- `sFx0D` is `sFx0` at (D), less the draft's facts. -/
theorem bootLeft.sFx0D_left (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (a : WalA GF) :
    bootLeft.sFx0D cfg cl a ⊢ bootLeft.sFx0 cfg (a, .tornD) := by
  unfold bootLeft.sFx0D bootLeft.sFx0
  letI := a.ext; letI := a.semOk; letI := a.has
  exact bootLeft.dbSideFP_left _ (bootLeft.dbLeftD_left cl) _

/-- `sFx0D_left`, unfolded. -/
theorem bootLeft.sFx0D_left' (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (a : WalA GF) :
    bootLeft.sFx0D cfg cl a ⊢ (letI := a.ext; letI := a.semOk; letI := a.has;
      bootLeft.dbSideF (config.snapDirOf cfg.DataDir') true) := by
  unfold bootLeft.sFx0D
  letI := a.ext; letI := a.semOk; letI := a.has
  exact bootLeft.dbSideFP_left _ (bootLeft.dbLeftD_left cl) _

/-- **The snapshot's input in every case**: `sFsn` in (A), (B), (C), `sFsnD` in (D). -/
def bootLeft.sFsnL (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (p : bootLeft.Ix GF) :
    IProp GF :=
  match p.2 with
  | .fresh => bootLeft.sFsn cfg p
  | .blank => bootLeft.sFsn cfg p
  | .unnamed => bootLeft.sFsn cfg p
  | .tornD => bootLeft.sFsnD cfg cl p.1

/-- **The backend file's side in every case**: `sFx0` in (A), (B), (C), `sFx0D` in (D). -/
def bootLeft.sFx0L (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (p : bootLeft.Ix GF) :
    IProp GF :=
  match p.2 with
  | .fresh => bootLeft.sFx0 cfg p
  | .blank => bootLeft.sFx0 cfg p
  | .unnamed => bootLeft.sFx0 cfg p
  | .tornD => bootLeft.sFx0D cfg cl p.1

/-- (case (D)) **After `wal.Exist`'s `true`, and after `Unsaved`'s `(true, nil)`**: the torn area and the backend
file's side over the draft. -/
def bootLeft.sFtD (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (a : WalA GF) : IProp GF :=
  iprop(bootLeft.walTornR cfg a ∗ bootLeft.sFx0D cfg cl a)

/-- **After `wal.Exist`'s `true`, in every case**: `bootLeft.sFt` (a clean blank WAL) in (A), (B), (C), `sFtD` in (D). -/
def bootLeft.sFtL (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (p : bootLeft.Ix GF) :
    IProp GF :=
  match p.2 with
  | .fresh => bootLeft.sFt cfg p
  | .blank => bootLeft.sFt cfg p
  | .unnamed => bootLeft.sFt cfg p
  | .tornD => bootLeft.sFtD cfg cl p.1

end states

end EtcdGrove
end Perennial
