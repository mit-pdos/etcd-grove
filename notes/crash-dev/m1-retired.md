# Milestone 1's boot-only theorem: retired (2026-12-12)

The user's decision, 2026-12-12 (via zeldovich-proving-3, the coordinator of #92): retire milestone 1's statement
`etcd_bootonly_robust_m1`, and no more special-case (boot-only) theorems. Work that serves only the boot-only theorem
stops. Ledger: `notes/specs-only/ledger.md`, 2026-12-12, "`Skel.bootCert.law` at the m1 realization".

## Why: the theorem was vacuous

`etcd_bootonly_robust_m1 (h : M1LeftOpen) : etcd_bootonly_robust.spec` (`m1/FacadeNsLinked.lean`) took `M1LeftOpen`:
`M1Left c d boot i` at every member. Its field `cert` was `bootCert.law ((m1R c d bl i).FD L)`, and that is refutable:

- `bootCert.law D := ∀ γd, ⊢ D.openCertU γd` (`skel/Specs/BootOps.lean:405`);
- at the realization, `openCertU cl γd = ∃ g, ⌜gnAt g γd⌝ ∗ …` (`m1/DataU.lean:786`), with
  `gnAt g γd := ∃ k, γd = gnEnc g.code k` and `gnEnc c k = 2^k * (2c+1) ≥ 1`;
- so at `γd = 0` the law is `⊢ False`. The key lemma (zeldovich-proving-3's `m1left/certcheck/CertFalseM1.lean`, built
  clean; axioms `propext, Classical.choice, Quot.sound`):

  ```lean
  theorem gnAt_zero' (g : DataGU) : ¬ gnAt g 0
  theorem m1_cert_false … (L : GooseLocalGS etcdDistGF) : ¬ bootCert.law ((m1R c d bl i).FD L)
  theorem m1Left_false … (hL : L.goose_go_local_context = lctx) : ¬ M1Left c d bl i
  ```

  and `m1LeftOpen_false_of_init`: `M1LeftOpen` is false whenever a generation at `lctx` exists, which adequacy needs.

The Go property behind the law (every commit of the backend opened at a first start stores consistent index 0) is
true of the boot-only program (`m1left/cert.md` §3); the defect is ours. Quantifying only over allocated `γd` would
not have been enough: `bootIcLaw`'s `∀ γA π Ir'` leaves the stored index free (`metaTMR`), so a provable law must also
fix the server's `γA`/`π` and name the pre-`Start` token (theorem A's applyOn work, `design.md` §5).

## What was removed

The three linking modules that assembled the boot-only statement, and nothing else imported:

- `m1/FacadeNsLinked.lean`: `M1Left`, `M1LeftOpen`, `m1Open_of_left`, `etcd_bootonly_robust_m1`, and law (4) at the
  boot-only realization over `M1Left` (`m1_ns`, `m1_walkHyps`, `m1_walRows`, `m1R`, `m1Img`, `m1Img_gen`), with its
  linking of the walk's callees (`m1_walkCallees`, `m1_wp_bootstrapCluster`) and two mask lemmas
  (`memberUN_sub_walMU`, `walStoreUN_sub_dataMU`);
- `m1/FacadeTopLinked.lean`: `M1Open`, `M1Hyps`, `imgOpen_of_m1`, `etcd_bootonly_robust_m1Open`, `m1_bootHyps`, and the
  boot-only instance of the parts (`m1Extra`: the image-side families `False`; `m1Parts`; `m1_preT`, `m1_files`);
- `skel/BootOnlyImgLinked.lean`: `Skel.ImgOpenLaws`, `etcdBootOnly_img`, `etcd_bootonly_robust_img`.

The generic pieces among them (the walk's linked callees, the mask lemmas, `m1_files`' first half) are in the parent
commit of the removal, to restore at theorem A's realization when its law (4) is assembled.

## What stays

- Theorem A, `Skel.etcdBootCOff_img` (`skel/ThmAImageLinked.lean`), and its import closure: none of the removed
  modules is in it.
- The m1 realization (`m1/DataU*`, `m1/WalU*`, `m1/Facade{Inst,Alloc,Laws,Lend,Raft,Rows,Files}`, `m1/RestTransfer`,
  `m1/WalDataCrash`, `m1/WalHistIntro`): the components theorem A's `ImgR.Hyps` is to be discharged from.
- Kept although, today, only the boot-only route used them (kept when in doubt, for theorem A's realization to reuse
  or retire): `skel/FacadeBootOnly.lean` (`ImgR.bootOnly`, `ImgR.BootHyps`, `laws_bootOnly`; `m1/FacadeRows.lean`
  imports it and states its `facade_*` lemmas at `ImgR.bootOnly`), `skel/NewServerFreshLaw4{,Linked}.lean` (law (4) at
  `ImgR.bootOnly`), the fresh walk `skel/BootFreshWalk{,G}.lean` with `skel/BootFreshStorage.lean`, and
  `skel/NewServerFresh{Core,CoreLinked,Seam,Maps}.lean`. `walkF.hyps` still has the field `cert : bootCert.law (R.FD L)`,
  refutable at `FDU`: restate it before using the walk at the m1 realization.
- The boot-only example's statement (`Spec/.../dist/bootonly/TopLevelRobustness.lean`) and its other proof route,
  milestone 3's `etcd_bootonly_robust_of_laws` and `etcdBootOnly_R`/`etcdBootOnly_viaSlot` (`bootonly/BootOnlyRobust.lean`,
  exported by `robust/Results.lean`), which do not go through milestone 1: whether those go too is the coordinator's
  open decision.

## The standing lesson

A milestone stated as `Open → Theorem` is only as good as `Open`. Before a milestone's open-hypothesis structure is
reported as progress, check that it is not refutable: prove it consistent where possible, or at least instantiate each
field at the realization and check that no field is `⊢ False` at some binder value the statement quantifies over (here
`γd = 0`, a value no allocation produces but the law's `∀ γd` still covers). A law over ghost names quantifies over the
names a handle owns, never over all of `GName`.
