/- Lean-first (no Rocq counterpart).

**Milestone 1, the facade laws law (4) takes** (etcd-grove-d4 hSC, group "facade", 2026-12-11; rows G2a, G2c, G2e,
G2f, G2g of `notes/crash-dev/obligations.md`; statements in `skel/Specs/FacadeRun.lean`). They are proved at the
boot-only realization of the member's parts (`memberParts`, `m1/FacadeInst.lean`):
* `facadeRun.law` (G2a; R1, I-N; `server.go:328`): `Run` is `runPartsD` (`m1/FacadeRows.lean`);
* `cfgOk.law` (G2c; `config.go:300-352`): `memberCfg`'s directories are the member's (`server/MemberDefs.lean:136-137`);
* `dataNamesOk.law` (G2e): the data store's constants;
* `dataPfx.law` (G2f; R1): the data store's handle carries the prefix's invariant (`dataStoreInvU`, `m1/DataU.lean:553`);
* `clId.law` (F1) and `clbNil.law` (`skelClb_nil`).

Defs tier: lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeInst
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.FacadeRun

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section laws

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.storage.wal.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF]
  (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
  (img : GooseLocalGS etcdDistGF → w64 → backend.Data → IProp etcdDistGF) (p : BackendPU etcdDistGF) (lim : w64) (X : MemberExtra etcdDistGF)

/-- **G2c, `cfgOk.law`** (`config.go:300-352`; `memberCfg`, `server/MemberDefs.lean:136-137`): the configuration
`NewServer` runs at names member `i`'s data directory and its dedicated WAL directory. -/
theorem facadeL_cfgOk :
    cfgOk.law (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)) d i := by
  intro m cl lg cluster pu cu fg hm
  have hn : memberNameD d i = m.name := by
    unfold memberNameD; rw [List.getD_eq_getElem?_getD, hm]; rfl
  show memberCfgOk (memberDataDir (memberNameD d i)) _
  rw [hn]
  refine ⟨rfl, ?_⟩
  exact srvWalDirOf_lit m.name

/-- **G2e, `dataNamesOk.law`**: at member `i`'s cluster, `NewServer`'s budget, the realization's image predicate and
the member's snapshot location. -/
theorem facadeL_dataNamesOk (L : GooseLocalGS etcdDistGF) :
    dataNamesOk.law (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)) L
      (memberClD c d bl).γ.cl (img L) (memberDataNU c d bl i).γsd :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **F1, `clId.law`**. -/
theorem facadeL_clId :
    clId.law (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i))
      (memberClD c d bl).γ.cl (memberIdD d i) :=
  ⟨rfl, rfl⟩

/-- **`clbNil.law`** (`skelClb_nil`). -/
theorem facadeL_clbNil :
    clbNil.law (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)) :=
  skelClb_nil (GF := etcdDistGF) (memberClD c d bl).γ.cl

/-- **G2a, `facadeRun.law`** (R1, I-N; `server.go:328`): the generation's request-id parts are `runPartsD`'s, at the
cluster's maps and the member's prefix. -/
theorem facadeL_run :
    facadeRun.law (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i))
      (memberClD c d bl).cnt (memberClD c d bl).wn (memberClD c d bl).fs
      (idPfxOf (W16 (uint.Z (memberIdD d i)))) := by
  intro L
  simp only [ImgR.bootOnly, ImgR.ofParts]
  iintro H
  iunfold runPartsD at H
  iexact H

/-- **G2f, `dataPfx.law`** (R1; `server.go:328`): the data store's handle carries the prefix's invariant
(`isDataStoreU_inv`, `dataStoreInvU`). -/
theorem facadeL_dataPfx :
    dataPfx.law (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i))
      (memberDataNU c d bl i).gen (memberDataNU c d bl i).pfx := by
  intro L γd
  simp only [ImgR.bootOnly, ImgR.ofParts, memberParts, FDU]
  iintro H
  iunfold isDataStoreU at H
  icases H with ⟨%g, -, Hs, -⟩
  iunfold dataStoreInvU at Hs
  icases Hs with ⟨-, -, Hp, -⟩
  iexact Hp

/-- **`builtC.law`** (L8, the lead's ruling): `R.BuiltC` is `builtCF` at the generation's heap. -/
theorem facadeL_builtC :
    builtC.law (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)) := by
  intro L srv ρ E₀ lg γn idm lm γl
  simp only [ImgR.bootOnly, ImgR.ofParts, memberParts]
  exact .rfl

/-- **G2b, the member's snapshot location from the rows** (I-S; the lead's revised text of 2026-12-11,
`∀ L, R.rows L ⊢ ⌜γ.snapLoc id = some γsd⌝`): the rows say `snapLoc id` is defined (`memberRowsD`, from the start's
share, `etcdstart.memberSlice`), and the data names' `γsd` is its value. -/
theorem facadeL_rowsSnap : ∀ L : GooseLocalGS etcdDistGF,
    (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).rows L ⊢
      ⌜(memberClD c d bl).γ.snapLoc (memberIdD d i) = some (memberDataNU c d bl i).γsd⌝ := by
  intro L
  simp only [ImgR.bootOnly, ImgR.ofParts]
  iintro H
  iunfold memberRowsD at H
  icases H with ⟨-, %h, -⟩
  ipureintro
  obtain ⟨⟨γd, hγ⟩, -⟩ := h
  simp only [memberDataNU, hγ, Option.getD_some]

/-- **The data store's apply cluster** (`dataCl.law`'s body, G2 r2 states it; skel 0f8a26171e `DataUI.cl`; I-B: the
backend's apply rows are certified at the member's cluster, `bootstrap.go:302-345`): `FDU` sets it to the backend
parameters' `p.cl`, which the deployment's parameters fix to the member's cluster (`hp`). -/
theorem facadeL_dataCl (hp : p.cl = (memberClD c d bl).γ.cl) : ∀ L : GooseLocalGS etcdDistGF,
    ((ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).FD L).cl = (memberClD c d bl).γ.cl := by
  intro L
  simp only [ImgR.bootOnly, ImgR.ofParts, memberParts, FDU]
  exact hp

end laws

end Skel
end etcd_dist
end EtcdGrove
end Perennial
