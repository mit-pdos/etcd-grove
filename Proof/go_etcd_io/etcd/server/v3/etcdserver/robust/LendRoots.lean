/- Lean-first (no Rocq counterpart).

**M′'s lend, pinned by the roots fragment** (#92 item 1, step A4, 2026-12-10). M′ (gap (L), H7-lend2, paused at
restcrash `121b4f69e3`) was blocked on (R): the take's lend record, kept in the timeless store body, holds the
lent file's directory as `osPathS R (snapDirOf c.dd) discard js` under the roots `R` of code's claim
(`nameAtFQH`'s `∃ R, osSharedInv R ∗ …`), and the store's own snapshot directory as a durable spine from the root
`(c.dd, jd) ∈ c.R`. Nothing related `R` to `c.R` in a ghost-only take (no state interpretation) or in the body
(`osSharedInv` is an invariant, not timeless), so `js = J` was unprovable at the take and at the crash.

The Linux file extension's roots fragment `osRoots R` (`GooseLang/Ext/Fs/TreeSharedRes.lean`: the generation's
roots, `OsGS.roots`; timeless and persistent; `osSharedInv_roots` gives it from a shared invariant) closes it:

- `lendRoots_of_shared`: at the take, code's `osSharedInv R ∗ osPathS R p dq js` gives the record's timeless
  `osRoots R ∗ osPathS R p dq js` (`osSharedInv_roots`);
- `lendRoots_js_eq`: the record's `osRoots R ∗ osPathS R (joinPath r cs) dq js` and the store's
  `osRoots R' ∗ osSpineDur jd cs J` with `(r, jd) ∈ R'` give `js = J` (`osPathS_agree_roots`), with no invariant
  opened: at the take, at the commit and inside the crash law alike.

Defs tier: lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage
public import GooseLang.Ext.Fs.PathAgree
public import GooseLang.Ext.Fs.TreeSharedRoots
public import Proof.go_etcd_io.etcd.server.v3.config.PathFits
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSnapCarve

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs

section lendRoots
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- A durable spine is a spine at `discard` (`DataRep.osSpineDur_spine`, restated here so that this module does
not import the store's representation). -/
theorem osSpineDur_spine' (j : Ino) (cs : List GoString) (j' : Ino) :
    osSpineDur (GF := GF) j cs j' ⊢ osSpine (L := hG.goose_localGS) j cs DFrac.discard j' := by
  induction cs generalizing j with
  | nil => simp only [osSpineDur, osSpine]; exact .rfl
  | cons x cs ih =>
    simp only [osSpineDur, osSpine]
    iintro ⟨%h, %J, Hn, %hc, -, Hs⟩
    iexists h, J
    iframe Hn
    isplitr; · ipureintro; exact hc
    iapply ih
    iexact Hs

/-- **At the take: the record's timeless half of code's claim on the directory.** Code's shared invariant gives
the roots fragment (`osSharedInv_roots`), which the timeless record keeps in its place. -/
theorem lendRoots_of_shared (R : Roots) (p : GoString) (dq : DFrac) (js : Ino) (E : CoPset) (hE : ↑osShN ⊆ E) :
    osSharedInv (L := hG.goose_localGS) R ∗ osPathS (L := hG.goose_localGS) R p dq js ⊢
      |={E}=> osRoots (L := hG.goose_localGS) R ∗ osPathS (L := hG.goose_localGS) R p dq js := by
  iintro ⟨#Hsi, Hp⟩
  imod osSharedInv_roots (L := hG.goose_localGS) R E hE $$ Hsi with Hr
  imodintro
  iframe Hr Hp

/-- **(R)'s missing step, `js = J`.** The record's directory (`osPathS R (joinPath r cs) dq js`, with its
`osRoots R`) is the store's (the durable spine `cs` from the root `(r, jd)` of the roots `R'`, with its
`osRoots R'`): the roots agree, and so do the two spines. No invariant is opened, so it holds in a timeless body,
in a ghost-only take and in the crash law. (For the snapshot directory: `r = c.dd`, `cs = [member, snap]`,
`config.snapDirOf c.dd = joinPath c.dd cs` by `snapDirOf_joinPath`.) -/
theorem lendRoots_js_eq (R R' : Roots) (r : GoString) (cs : List GoString) (dq : DFrac) (jd js J : Ino)
    (hR' : RootsOk R') (hjd : (r, jd) ∈ R') (hcs : ∀ c ∈ cs, NameOk c) :
    osRoots (L := hG.goose_localGS) R -∗ osPathS (L := hG.goose_localGS) R (joinPath r cs) dq js -∗
      osRoots (L := hG.goose_localGS) R' -∗ osSpineDur (GF := GF) jd cs J -∗ ⌜js = J⌝ := by
  iintro Hr Hp Hr' Hsp
  ihave Hs := osSpineDur_spine' jd cs J $$ Hsp
  ihave Hp' : osPathS (L := hG.goose_localGS) R' (joinPath r cs) DFrac.discard J $$ [Hs]
  · unfold osPathS
    iexists r, jd, cs
    isplitr
    · ipureintro; exact ⟨hR', hjd, hcs, rfl⟩
    iexact Hs
  iapply osPathS_agree_roots (L := hG.goose_localGS) R R' (joinPath r cs) dq DFrac.discard js J
    $$ Hr Hr' Hp Hp'

/-- (#92 d4 M′ C2, 2026-12-10) **A root's snapshot directory is its `member/snap`** (`snapDirOf_joinPath` at a root of
well-formed roots: `RootForm`'s names are path elements, so the root is a clean absolute path, as `etcdstart`'s
`cleanAbsPath_of_rootForm`). What `lendRoots_js_eq` needs of the store's directory `c.dd`, whose root `(c.dd, jd) ∈ c.R`
the born arms keep, at the take (no `cleanAbsPath` premise in reach there). -/
theorem snapDirOf_joinPath_root {R : Roots} {dd : GoString} {jd : Ino} (hR : RootsOk R) (h : (dd, jd) ∈ R) :
    config.snapDirOf dd = joinPath dd [go!"member", go!"snap"] := by
  have hf := (hR.2.2 (dd, jd) h).1
  obtain ⟨cs, hne, hok, hr⟩ := hf
  simp only at hr
  have hcl : cleanAbsPath dd := by
    refine ⟨cs, hne, fun c hc => ?_, ?_⟩
    · obtain ⟨h1, h2, h3, h4, -⟩ := hok c hc
      exact ⟨h1, h4, h2, h3⟩
    · rw [hr]
      simp only [joinPath, List.nil_append, List.flatMap_def]
      congr 1
  rw [config.snapDirOf_cleanAbs (bootSnap.cleanAbs_of_cleanAbsPath hcl)]
  simp [Fs.child, joinPath, List.append_assoc]

end lendRoots

end Robust
end EtcdGrove
end Perennial

end
