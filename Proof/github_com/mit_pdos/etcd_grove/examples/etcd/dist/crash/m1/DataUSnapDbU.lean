/- Lean-first (no Rocq counterpart).

**Milestone 1, D3-19: the spine's `db` file at rest, settled and non-empty in the blank arm** (etcd-grove-d4 hSC,
sub-helper D3b3, 2026-12-11; the data lead's decision (a)).

`Robust.dataSnapDbIdleH`'s blank arm holds `fileHoldsMDurS`, which admits the empty file (`boltImage [] ∅`): the
crash-mode `Open` takes only `fileHoldsMDurCI` (`bbolt.openFileC`), so the spine arm's open (`bootstrap.go:101`, over a
crashed first start's `member/snap`) could not lend it. The only producer of that arm is the crash of the `.first`
row's `dbKeepFS`, whose image arm (`dbIdleS`) is non-empty (`0 < bs.length`); `Robust.dbKeepF_crashD` lost that by
weakening to `dbIdle`. Here:

* `dataSnapFileU`, `dataSnapDbIdleHU`: the m1 form, its blank arm `fileHoldsMDurC` (I-F/I-B: a backend file a crash
  leaves is settled and, unless `init`'s leftover, a non-empty bolt image: `bbolt` `Open` writes the empty file's first
  pages before any data, `db.go` `Open`/`init`; a crash keeps its durable bytes);
* `dataSnapDbIdleHU_H`: the old form (for consumers that still read it);
* `dataSnapDbIdleHU_lend`: the crash-mode `Open`'s file (`openFileC`) at the data `o.getD ∅`, with its give-back;
* `dataSnapFileU_crash`: the file across a crash (`fileHoldsMDurC_crash`, `fileInitC_crash`);
* `dbKeepFS_crashDU`: the `.first` row's file across a crash into `dataSnapFileU` (`dbKeepF_crashD` over `dbIdleS`).

Defs tier: definitions and lemmas. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestCrash

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust

section file
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- (D3-19) **The file `i` at the snapshot directory's `db`, at rest, at the data `D`** (I-F, I-B): `init`'s leftover
at `∅` (a crash inside `bbolt`'s `init`, `db.go` `Open` on an empty file), or a settled non-empty bolt image
(`fileHoldsMDurC`) of `∅` or the meta bucket alone (a first start's backend before any commit past `Finalize`'s
pre-image, `bootstrap.go:322-345`), or, at `blank = true`, of any data (`Robust.dataDbLeftAt`'s second arm, kept
non-empty: what `dbIdleS`'s image arm records, `0 < bs.length`). -/
def dataSnapFileU (i : Ino) (blank : Bool) (D : backend.Data) : IProp GF :=
  iprop((⌜D = ∅⌝ ∗ bbolt.fileHoldsMDurCI i ∅) ∨
    (bbolt.fileHoldsMDurC i D ∗
      ⌜D = ∅ ∨ D = (∅ : bbolt.Data).insert go_etcd_io.etcd.server.v3.storage.schema.metaName ∅⌝) ∨
    (⌜blank = true⌝ ∗ bbolt.fileHoldsMDurC i D))

instance dataSnapFileU_timeless (i : Ino) (blank : Bool) (D : backend.Data) :
    Timeless (dataSnapFileU (GF := GF) i blank D) := by
  unfold dataSnapFileU; infer_instance

/-- (D3-19, the data lead's decision (a), 2026-12-11) **The snapshot directory's `db` name at rest, at the abstract
`db` `o`** (I-F; `Robust.dataSnapDbIdleH` with its blank arm settled and non-empty, `dataSnapFileU`): no file, or the
file `i` holding `o`'s data (`none` read as `∅`). What the crash-mode `Open` of a first start over a crashed first
start's spine takes (`bootstrap.go:101`, `:323-326`; `dataSnapDbIdleHU_lend`). -/
def dataSnapDbIdleHU (hs : NamesH) (blank : Bool) (o : Option backend.Data) : IProp GF :=
  iprop(⌜hs.cur !! go!"db" = none ∧ o.getD ∅ = ∅⌝ ∨
    ∃ i, ⌜hs.cur !! go!"db" = some (.file i)⌝ ∗ dataSnapFileU i blank (o.getD ∅))

instance dataSnapDbIdleHU_timeless (hs : NamesH) (blank : Bool) (o : Option backend.Data) :
    Timeless (dataSnapDbIdleHU (GF := GF) hs blank o) := by
  unfold dataSnapDbIdleHU; infer_instance

/-- The old form (`Robust.dataSnapDbIdleH`): the blank arm's file is settled (`fileHoldsMDurC_S`). -/
theorem dataSnapDbIdleHU_H (hs : NamesH) (blank : Bool) (o : Option backend.Data) :
    dataSnapDbIdleHU (GF := GF) hs blank o ⊢ dataSnapDbIdleH hs blank o := by
  unfold dataSnapDbIdleHU dataSnapDbIdleH dataSnapFileU
  iintro (%h | ⟨%i, %hi, (⟨%ho, Hf⟩ | ⟨Hf, %hD⟩ | ⟨%hb, Hf⟩)⟩)
  · ileft; ipureintro; exact h
  · iright; iexists i
    isplitr; · ipureintro; exact hi
    ileft; iframe Hf; ipureintro; exact ho
  · iright; iexists i
    isplitr; · ipureintro; exact hi
    iright; ileft; iframe Hf; ipureintro; exact hD
  · iright; iexists i
    isplitr; · ipureintro; exact hi
    iright; iright
    isplitr; · ipureintro; exact hb
    iapply bbolt.fileHoldsMDurC_S $$ Hf

/-- **The file as the crash-mode `Open` takes it** (`openFileC` at the data `o.getD ∅`; `bootstrap.go:326`), with the
wand giving the rows back (the open's abort). -/
theorem dataSnapDbIdleHU_lend (hs : NamesH) (blank : Bool) (o : Option backend.Data) :
    dataSnapDbIdleHU (GF := GF) hs blank o ⊢
      bbolt.openFileC hs go!"db" (o.getD ∅) ∗
      (bbolt.openFileC hs go!"db" (o.getD ∅) -∗ dataSnapDbIdleHU hs blank o) := by
  iintro H
  iunfold dataSnapDbIdleHU at H
  icases H with (⟨%hn, %ho⟩ | ⟨%i, %hi, Hf⟩)
  · have he : bbolt.openFileC (GF := GF) hs go!"db" (o.getD ∅) = iprop(⌜o.getD ∅ = ∅⌝) := by
      simp only [bbolt.openFileC, hn]
    rw [he]
    isplitr; · ipureintro; exact ho
    iintro -
    iunfold dataSnapDbIdleHU
    ileft; ipureintro; exact ⟨hn, ho⟩
  have he : bbolt.openFileC (GF := GF) hs go!"db" (o.getD ∅) = bbolt.fileHoldsMDurCI i (o.getD ∅) := by
    simp only [bbolt.openFileC, hi]
  rw [he]
  iunfold dataSnapFileU at Hf
  icases Hf with (⟨%ho, Hf⟩ | ⟨Hf, %hD⟩ | ⟨%hb, Hf⟩)
  · have ho' : o.getD ∅ = (∅ : backend.Data) := ho
    rw [ho']
    iframe Hf
    iintro Hf
    iunfold dataSnapDbIdleHU
    iright; iexists i
    isplitr; · ipureintro; exact hi
    iunfold dataSnapFileU
    ileft; isplitr; · ipureintro; exact ho
    iexact Hf
  · isplitl [Hf]
    · iunfold bbolt.fileHoldsMDurCI; ileft; iexact Hf
    iintro Hf
    iunfold dataSnapDbIdleHU
    iright; iexists i
    isplitr; · ipureintro; exact hi
    iunfold dataSnapFileU
    iunfold bbolt.fileHoldsMDurCI at Hf
    icases Hf with (Hf | ⟨%he, Hf⟩)
    · iright; ileft; iframe Hf; ipureintro; exact hD
    · ileft; isplitr; · ipureintro; exact he
      iunfold bbolt.fileHoldsMDurCI; iright
      isplitr; · ipureintro; rfl
      iexact Hf
  · isplitl [Hf]
    · iunfold bbolt.fileHoldsMDurCI; ileft; iexact Hf
    iintro Hf
    iunfold dataSnapDbIdleHU
    iright; iexists i
    isplitr; · ipureintro; exact hi
    iunfold dataSnapFileU
    iunfold bbolt.fileHoldsMDurCI at Hf
    icases Hf with (Hf | ⟨%he, Hf⟩)
    · iright; iright; iframe Hf; ipureintro; exact hb
    · ileft; isplitr; · ipureintro; exact he
      iunfold bbolt.fileHoldsMDurCI; iright
      isplitr; · ipureintro; rfl
      iexact Hf

end file

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **The file at rest across a crash** (`fileHoldsMDurC_crash`, `fileInitC_crash`: the crash keeps its durable bytes). -/
theorem dataSnapFileU_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (i : Ino) (hi : i ∉ D) (hn : Named V'.now i) (blank : Bool) (Dt : backend.Data) :
    ⊢ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗
      dataSnapFileU (hG := ⟨G, L⟩) i blank Dt -∗
      dataSnapFileU (hG := ⟨G, L'⟩) i blank Dt ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (i :: D) tt V' := by
  iintro Hr Hf
  unfold dataSnapFileU
  icases Hf with (⟨%ho, Hf⟩ | ⟨Hf, %hD⟩ | ⟨%hb, Hf⟩)
  · unfold bbolt.fileHoldsMDurCI
    icases Hf with (Hf | ⟨-, Hf⟩)
    · icases bbolt.fileHoldsMDurC_crash Q L L' D tt V' i hi hn ∅ $$ Hr Hf with ⟨Hf, Hr⟩
      iframe Hr
      ileft; isplitr; · ipureintro; exact ho
      ileft; iexact Hf
    · icases bbolt.fileInitC_crash Q L L' D tt V' i hi hn $$ Hr Hf with ⟨Hf, Hr⟩
      iframe Hr
      ileft; isplitr; · ipureintro; exact ho
      iright
      isplitr; · ipureintro; rfl
      iexact Hf
  · icases bbolt.fileHoldsMDurC_crash Q L L' D tt V' i hi hn Dt $$ Hr Hf with ⟨Hf, Hr⟩
    iframe Hr
    iright; ileft; iframe Hf; ipureintro; exact hD
  · icases bbolt.fileHoldsMDurC_crash Q L L' D tt V' i hi hn Dt $$ Hr Hf with ⟨Hf, Hr⟩
    iframe Hr
    iright; iright; iframe Hf; ipureintro; exact hb

/-- **The `.first` row's file across a crash, settled and non-empty** (`Robust.dbKeepF_crashD` over `dbKeepFS`, not
weakened to `dbIdle`): the file is durable and its size cannot move, so the crash keeps its bytes (`durSt_crashed`):
`dbIdleS`'s `init` arm gives `init`'s leftover again, its image arm (non-empty) the settled file at `Dk`. -/
theorem dbKeepFS_crashDU (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool) (Dk : bbolt.Data) (K : Nat → Prop) (i : Ino)
    (hK : ∀ y e E, (y, e, E) ∈ hs.ents → y < n → K y)
    (hent : V'.now.entry js go!"db" = some (.file i)) (hf : hs.valAfter js K go!"db" = some (.file i))
    (hi : i ∉ D) :
    ⊢ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗
      dbKeepFS (G := G) (L := L) js hs n blank Dk -∗
      dataSnapFileU (hG := ⟨G, L'⟩) i blank Dk ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (i :: D) tt V' := by
  iintro Hr Hk
  iunfold dbKeepFS at Hk
  icases Hk with ⟨%γk, %s, -, Hs, -, %htie, -, -, -, Hidle⟩
  have hsi := htie K hK i hf
  rcases s with _ | ⟨i', x⟩
  · cases hsi
  cases hsi
  dsimp only [invResS]
  icases Hs with ⟨Hm, Hb⟩
  icases (invBytes_runs (L := L) i x).1 $$ Hb with Hb
  icases metaRes_take Q L L' D tt V' i hi x $$ Hr Hm Hb with ⟨%fo, %hfo, Hf, Hr, -, -⟩
  obtain ⟨hfc, hnm, hseen⟩ := hfo
  obtain ⟨f, rfl⟩ := Option.isSome_iff_exists.1 (hnm ⟨js, go!"db", hent⟩)
  iframe Hr
  unfold osFileStartO osFileStart
  icases Hf with ⟨Hm', Hb'⟩
  have hfs : f.size = f.contents.length := by simp [OsFile.contents]
  dsimp only [dbIdleS]
  unfold dataSnapFileU
  icases Hidle with ⟨%m, %bs, %hx, (%hini | ⟨%hm, Hrc, %hst⟩)⟩
  · -- `init`'s leftover again
    subst hx
    obtain ⟨-, -, hlo, hhi⟩ := bbolt.initImgC_size hini.1
    have hcon : f.contents = bs := durSt_crashed hlo hhi hfc
    subst hcon
    have hvm : (durSt m f.contents).vmeta = m := by simp [CSt.vmeta, durSt]
    rw [hvm] at hseen
    ileft
    isplitr; · ipureintro; exact hini.2
    iunfold bbolt.fileHoldsMDurCI; iright
    isplitr; · ipureintro; rfl
    iapply (bbolt.fileInitC_iff (hG := ⟨G, L'⟩) i).2
    iexists initMeta f, f.contents
    iframe Hm' Hb'
    ipureintro; exact bbolt.initImgC_crash hini.1 hseen
  · -- the image arm: the crash keeps the (non-empty) bytes, at `Dk`
    subst hx
    obtain ⟨-, -, hlo, hhi, himg, hlen⟩ := hm
    have hcon : f.contents = bs := durSt_crashed hlo hhi hfc
    subst hcon
    obtain ⟨hpos, -, -, hD⟩ := hst
    ihave Hc : bbolt.fileHoldsMDurC (hG := ⟨G, L'⟩) i Dk $$ [Hm' Hb' Hrc]
    · unfold bbolt.fileHoldsMDurC
      iexists initMeta f, f.contents
      iframe Hm' Hb'
      isplitr
      · ipureintro
        exact ⟨rfl, hfs, hfs, hfs, hpos, rfl, ⟨[f.size], rfl, fun x hx => by
          rw [List.mem_singleton] at hx; rw [hx]; exact hfs⟩, himg, hlen⟩
      iapply bbolt.boltImageRcpt_gen G L L' f.contents $$ Hrc
    rcases hD with hD | hD | hb
    · iright; ileft; iframe Hc; ipureintro; exact .inl hD
    · iright; ileft; iframe Hc; ipureintro; exact .inr hD
    · iright; iright; iframe Hc; ipureintro; exact hb

end crash

end Skel
end etcd_dist
end EtcdGrove
end Perennial
