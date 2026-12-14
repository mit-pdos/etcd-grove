/-
**A received snapshot's database file, taken from the snapshot directory to be opened** (wal-link L2,
T1, decided by etcd-grove-03, 2026-11-17; `notes/axiom-review/releasesnapdbs.md`). Lean-first.

`snapHeld p D R'` is the file at `p` holding `D` (`backend.fileAtDurS`, the claim on its name with the
file, both durable and the file settled: the durable take, 2026-12-05; until then `backend.fileAt`, lean's S5,
merged 2026-11-19; before that `fileHolds`) together with the taker's resource `R'`,
sealed: the
directory's take (`snapDir_take`, `Proof/.../rafthttp/Net.lean`) makes it, and only
`OpenSnapshotBackend`'s proof opens it (it imports this module with `import all`), after its rename
moved the file onto the backend's path. While the token exists nobody holds the file's `fileAt`
at its directory path, and the taker's `R'` (from which the taker could make the directory's removal
fact of the file, e.g. the server's removal counter's authority) is locked in it: so no
`ReleaseSnapDBs`/`Release` caller holds that removal fact, and Go, which removes by listing the
directory, does not remove the held file (the refutation of 2026-11-17: a held `fileHolds` framed
across a `ReleaseSnapDBs` above its index).

The token is opened only by `OpenSnapshotBackend`'s proof: no public lemma here unseals it (AR-7,
2026-12-02, #50: a public opener, `snapHeld_restart`, with `ReleaseSnapDBs.wp_proof` refuted the seal,
and the restart's `.snap.db` recovery now hands the sealed token to `bootstrap`'s contracts instead).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvSnapshot
public import GooseLang.Ext.Fs.PathAgree

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace storage

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The snapshot file at `p` holding `D`, taken with the taker's `R'`** (sealed; see the file
header). (The durable take, B4-R R4 point 3, 2026-12-05; etcd-grove-03 #50 7439004809, with (iii′) and (α),
7439081520: generalized in place) The file durable and settled, as the directory kept it (`backend.fileAtDurS`:
its name and bytes durable, `nameCrash … durNamed`, no sync cut and its crash sizes known); until then the plain
`backend.fileAt`, which dropped what the `.recover` rows need of the snapshot's file. -/
@[no_expose] def snapHeld (p : GoString) (D : backend.Data) (R' : IProp GF) : IProp GF :=
  iprop(backend.fileAtDurS p D ∗ R')

/-- The token from its parts (the directory's take). Harmless to clients: it only seals. -/
theorem snapHeld_intro (p : GoString) (D : backend.Data) (R' : IProp GF) :
    backend.fileAtDurS p D ∗ R' ⊢ snapHeld p D R' := by
  unfold snapHeld; exact .rfl

/-- **`snapHeld` at code's fraction `c1` of the file's name claim, with what the taker lends of the file** (sealed, as
`snapHeld`; M′, #92 H7-restcrash 2026-12-09, design (B) approved by the coordinator via the H7 lead, ledger "M′"):
the claim on the name `p` at `c1` (`backend.nameAtFQH`, its directory `js`, name `b`, history `h` and inode `i`
named; (a‴), #92 H7-lend 2026-12-09: the directory `js` a parameter, so that a taker keeping a share of the claim knows
its directory, and `OpenSnapshotBackend` can tell the taker's update that it is the backend's directory), the name's crash promise (`backend.nameCrash … durNamed i`: saved, durable) and `F i`, what the taker lends of
the file (the plain take: the settled durable file, `snapHeldQ_one`; the robust revival's lend: nothing, the data
store keeping the file and the rest of the claim, so that a crash before the rename is durable finds the snapshot's
file in the store's record), with the taker's `R'`. `OpenSnapshotBackend`'s proof is its only opener. -/
@[no_expose] def snapHeldQ (p : GoString) (c1 : Qp) (js : Fs.Ino) (F : Fs.Ino → IProp GF) (R' : IProp GF) : IProp GF :=
  iprop(backend.onFs iprop(∃ (b : GoString) (h : Fs.NamesH) (i : Fs.Ino),
      backend.nameAtFQH p c1 js b h i ∗ backend.nameCrash h js b (backend.durNamed i) ∗ F i) ∗ R')

/-- The fractional token from its parts (the robust revival's lend). Harmless to clients: it only seals. -/
theorem snapHeldQ_intro (p : GoString) (c1 : Qp) (js : Fs.Ino) (F : Fs.Ino → IProp GF) (R' : IProp GF) :
    backend.onFs iprop(∃ (b : GoString) (h : Fs.NamesH) (i : Fs.Ino),
      backend.nameAtFQH p c1 js b h i ∗ backend.nameCrash h js b (backend.durNamed i) ∗ F i) ∗ R' ⊢
      snapHeldQ p c1 js F R' := by
  unfold snapHeldQ; exact .rfl

/-- **The whole token is `snapHeld`** (M′): at the whole claim and the settled durable file, `snapHeldQ` (at some directory
`js`) is the plain take's token (`OpenSnapshotBackend.spec_plain`'s callers, and every caller of the bootstrap specs at
the plain point). -/
theorem snapHeldQ_one (p : GoString) (D : backend.Data) (R' : IProp GF) :
    (∃ js : Fs.Ino, snapHeldQ p 1 js (fun i => backend.onFs (bbolt.fileHoldsMDurS i D)) R') ⊣⊢ snapHeld p D R' := by
  unfold snapHeldQ snapHeld backend.fileAtDurS
  rcases hfs : backend.theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [backend.onFs_none hfs]
    constructor
    · iintro ⟨%js, H⟩; iexact H
    · iintro ⟨H, -⟩; iexfalso; iexact H
  · letI := S; letI := ok; letI := has
    simp only [backend.onFs_some hfs]
    constructor
    · iintro ⟨%j, ⟨%b, %h, %i, Hn, #Hc, Hf⟩, HR⟩
      iframe HR
      iapply backend.fileAtCrashFS_join p D backend.durNamed j b h i
      iframe Hn Hc Hf
    · iintro ⟨Hf, HR⟩
      icases backend.fileAtCrashFS_split p D backend.durNamed $$ Hf with ⟨%j, %b, %h, %i, Hn, #Hc, Hf⟩
      iexists j
      iframe HR
      iexists b, h, i
      iframe Hn Hc Hf

/-- (M′ (B)/(R), #92 H7-lend2 2026-12-09, ledger "the lend record at code's directory") **The whole token lent**: code's
half of the name claim at the file's directory `js`, lending nothing of the file but its inode (`F := (· = i)`), and the
taker's record: the other half of the claim, the crash promise (persistent, code keeps it too), the settled durable file,
the shared invariant at the claim's roots `R` and the directory's path at `R` (discarded: code's fraction of the path is
discarded too, `nameAtFQH` takes any). Code's part stays sealed (`snapHeldQ`), and the record holds half of the name's
claim, so neither side alone can remove or replace the name. -/
theorem snapHeld_lend (p : GoString) (D : backend.Data) (R' : IProp GF) :
    snapHeld p D R' ⊢ |==> ∃ (js i : Fs.Ino),
      snapHeldQ p (1 : Qp).half js (fun i' => iprop(⌜i' = i⌝)) R' ∗
      backend.onFs iprop(∃ (R : Fs.Roots) (d b : GoString) (h : Fs.NamesH),
        ⌜p = Fs.child d b ∧ NameOk b ∧ h.cur !! b = some (.file i)⌝ ∗ Fs.osSharedInv R ∗
        Fs.osPathS R d DFrac.discard js ∗ Fs.osNames js (.only [b]) (DFrac.own (1 : Qp).half) h ∗
        backend.nameCrash h js b (backend.durNamed i) ∗ bbolt.fileHoldsMDurS i D) := by
  unfold snapHeld snapHeldQ backend.fileAtDurS
  rcases hfs : backend.theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [backend.onFs_none hfs]
    iintro ⟨H, -⟩; iexfalso; iexact H
  · letI := S; letI := ok; letI := has
    simp only [backend.onFs_some hfs]
    iintro ⟨Hf, HR⟩
    icases backend.fileAtCrashFS_split p D backend.durNamed $$ Hf with ⟨%js, %b, %h, %i, Hn, #Hc, Hf⟩
    iunfold backend.nameAtFQH at Hn
    icases Hn with ⟨%R, %d, %dq, %qc, %hp, #Hinv, #Hsh, Hp, Hcp, Hn⟩
    imod Fs.osPathS_persist R d dq js $$ Hp with #Hp
    ihave Hn2 : iprop(Fs.osNames js (.only [b]) (DFrac.own ((1 : Qp).half + (1 : Qp).half)) h) $$ [Hn]
    · rw [Qp.half_add_half]; iexact Hn
    icases (Fs.osNames_frac js (.only [b]) (1 : Qp).half (1 : Qp).half h).1 $$ Hn2 with ⟨Hn1, Hn2⟩
    imodintro
    iexists js, i
    isplitl [Hn1 Hcp HR]
    · iframe HR
      iexists b, h, i
      isplitl [Hn1 Hcp]
      · iunfold backend.nameAtFQH
        iexists R, d, DFrac.discard, qc
        iframe Hinv Hsh Hp Hcp Hn1
        ipureintro; exact hp
      iframe Hc
      ipureintro; rfl
    iexists R, d, b, h
    iframe Hsh Hp Hn2 Hc Hf
    ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩

/-- Frame an extra postcondition resource onto `snapHeldQ`. -/
theorem snapHeldQ_frame (p : GoString) (c1 : Qp) (js : Fs.Ino) (F : Fs.Ino → IProp GF) (R' : IProp GF) :
    snapHeldQ p c1 js F iprop(True) ∗ R' ⊢ snapHeldQ p c1 js F R' := by
  unfold snapHeldQ
  iintro ⟨⟨H, -⟩, HR⟩
  iframe H HR

end defs

end storage
end EtcdGrove
end Perennial
