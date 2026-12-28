/- Lean-first (no Rocq counterpart).

**`bootstrapSnapshot` without the open handle's restart** (bsnap, the data lead's request 2026-12-11; I-S). The
first-start boot (`etcd_dist`'s M1 data store, `DataUBoot.lean`) calls `bootstrapSnapshot` (`bootstrap.go:69`,
`:214-257`) only in its `.lent` mode or in its `.restart` mode over the snapshot directory's crash-image prefix
(`snapDirPre`, a crashed first start's `member/snap`); never over the open handle (`snapDirInvH`), whose route
needs `bootstrapSnapDirCleanOpen.spec` (a `?` law). `bootstrapSnapshot.specPre` is that part of
`bootstrapSnapshot.spec`: the `.lent` triples (`specLent`) and the `.restart` triple at `snapDirPre` alone
(`specRestartPre`), the same pre and post otherwise (`bootstrap.go:214-257`; `bootstrapSnapDirClean.spec` is the
prefix's law). `bootstrapSnapshot.specPre_of`: the full spec gives it. Proved without `bootstrapSnapDirCleanOpen`
by `bootstrapSnapshot.wp_proofPre` (`bootstrapSnapshot.lean`).

Defs tier: definitions and a weakening lemma; no proof of a Go function. -/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapSnapshot

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (bsnap; I-S) **`bootstrapSnapshot` at a first start** (`.lent`): `bootstrapSnapshot.specAt` at every `.lent`
mode (`bootstrap.go:214-257`). -/
abbrev bootstrapSnapshot.specLent : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (R : Fs.Roots) (jm : Fs.Ino) (qm : Qp) (hm : Fs.NamesH)
    (sn : Option (Fs.Ino × Fs.NamesH)) (nl : Nat) (q r : Qp) (Ld : Fs.NamesH → IProp GF)
    (LdJ : Fs.Ino → Fs.NamesH → IProp GF),
  bootstrapSnapshot.specAt (GF := GF) cfg (.lent R jm qm hm sn nl q r Ld LdJ)

/-- (bsnap; I-S) **`bootstrapSnapshot` at a restart over the snapshot directory's prefix** (`.restart`'s triple with
its pre's `snapDirPre` disjunct alone: a crash image's `member/snap`, `bootstrapSnapDirClean.spec`'s route;
`bootstrap.go:214-257`). -/
abbrev bootstrapSnapshot.specRestartPre : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : w64 → IProp GF) (C : IProp GF),
  cfg.DataDir'.length < 2 ^ 60 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (snapDirPre (config.snapDirOf cfg.DataDir') γd img Rm C ∗ backend.onFs Fs.osAboveInv) }}
    (App (Val (@! bootstrapSnapshot)) (Val #cfg))
  {{ (ss : Loc), RET #ss;
      snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
      snapDirInvH (config.snapDirOf cfg.DataDir') γd img Rm ∗ snapDirAll γd ∗ C }}

/-- (bsnap) **`bootstrapSnapshot` without the open handle's restart**: `specLent` and `specRestartPre`. -/
abbrev bootstrapSnapshot.specPre : Prop :=
  bootstrapSnapshot.specLent (GF := GF) ∧ bootstrapSnapshot.specRestartPre (GF := GF)

/-- The full spec gives the narrower one (its `.restart` pre's first disjunct). -/
theorem bootstrapSnapshot.specPre_of (h : bootstrapSnapshot.spec (GF := GF)) : bootstrapSnapshot.specPre (GF := GF) := by
  refine ⟨fun cfg R jm qm hm sn nl q r Ld LdJ => h cfg _, fun cfg γd img Rm C hlen => ?_⟩
  have h1 := h cfg (.restart γd img Rm C) hlen trivial
  iintro %Φ ⟨#Hpkg, #Hz, Hsd, Hab⟩ HΦ
  iapply h1 $$ [Hsd Hab] HΦ
  iframe Hpkg Hz
  isplitl [Hsd]
  · ileft; iexact Hsd
  iexact Hab

end spec

end EtcdGrove
end Perennial
