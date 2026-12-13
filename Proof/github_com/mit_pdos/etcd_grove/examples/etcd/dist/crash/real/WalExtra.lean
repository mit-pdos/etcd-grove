/- Lean-first (no Rocq counterpart).

**The real realization's WAL and raft families (raftcrash, piece 1, 2026-12-11; I-R, I-S)**: the `MemberExtra` rows a
restart's realization takes from the WAL and raft side, over the m1 parts (`memberParts`), and the `ImgR.Specs` fields
they meet on their own.

* `realProtoX`: raft's crashed durable state over the crashed WAL state (`raftProtoX`, E1: what `rnDurK_crash.law`
  leaves, C10) with the member's rows. The rows ride here, not in raft's mark: m1's mark `RH` is the lender invariant
  (`memberRH`), which holds no rows, so `skel/RaftProto.lean`'s `RaftProtoR` (whose `rh` sets `RH := rows`) does not
  apply. The WAL keep's crash law gives them from its persistent keep.
* `realProtoI`: the protocol state at an image (`raftProtoP` at `.image`: I-R at the image, `raftDurAt`, with the rows).
* `RecRel := recRelSkel` (B11), `CodeR` at an image the armed vacancy and crash image (E5: what `RestartNode`'s caller takes).
* `CrI`: the issuer's share of a running member's crash, `idIssueCrashStart` (ruling (A)).
* `realSD`: the certificates of the WAL's snapshot records, `SDK (srvSnapSd γd γf)` at the deployment's context (C9,
  coordinator ruling 2026-12-11: the per-open backend floor `γf`); `realExtra` takes it at the member's snapshot names
  `(memberDataNU c d bl i).γsd`, the data side's (S5, audit #92 7653609944), not `ImgR.SD`'s `γd` argument.
* `realE_protoCrash`, `realE_protoRest`, `realE_raftOpen`: `ImgR.Specs`' `protoCrash` (E3), `protoRest` (E4), and
  the raft half of `walOpen` (E5; ledger K1, until then the field `raftOpen`) at the realization from these parts. `protoCrash` needs no credit: arm `R`'s raft part is dropped
  (raft's state is in `ProtoX`, and the next generation's protocol state is built from `ProtoX` alone).

The code's handles `CodeW`, `CodeD`, `CodeWF`, `CodeDF` are parameters (pieces 4 and 5), and so is a restart's built
row `BuiltR` (restart walk G3).

Defs tier: definitions and lemmas, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepR
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BootFixTie
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeInst
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalKeepBorn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalPinF
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataFloorDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalFloorNz

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open Perennial.EtcdGrove.Robust (WalAbs MemberDur DiskImage)
open Perennial.EtcdGrove.Skel.Model (recover)
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section real
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **Raft's crashed state with the member's rows** (`ImgR.ProtoX`; E1, I-R; see the module's docstring). -/
def realProtoX (cl : Cluster) (id : w64) (rows : IProp GF) (L : GooseLocalGS GF) (w : WalAbs) : IProp GF :=
  iprop(raftProtoX (hG := ⟨G, L⟩) cl id w ∗ rows)

/-- **The protocol state at an image** (`ImgR.Parts.ProtoI`; E1, I-R): I-R at the image with the rows. -/
def realProtoI (cl : Cluster) (id : w64) (rows : IProp GF) (L : GooseLocalGS GF) (x : DiskImage) : IProp GF :=
  raftProtoP (hG := ⟨G, L⟩) cl id rows (.image x)

/-- **The certificates of the WAL's snapshot records** (`ImgR.SD`; I-S, C9): `SDK` of the dist's `srvSnapSd γd γf` (its
`.snap.db` saved, or the backend's durable floor `γf` through the record), at the deployment's context. -/
def realSD (L : GooseLocalGS GF) (γd γf : GName) (j : Nat) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  Robust.SDK (bkImage.srvSnapSd γd γf) j

instance realSD_persistent (L : GooseLocalGS GF) (γd γf : GName) (j : Nat) :
    Persistent (realSD (G := G) L γd γf j) := by
  unfold realSD; infer_instance

/-- **The restart's raft input for the code** (`ImgR.CodeR` at an image; E5, I-R; 1b (a), ledger 2026-12-11;
`bootstrap.go:646-675` → raft `RestartNode`): the armed vacancy and the image's records. The WAL store owns the
durable state until the handoff to raft. -/
def realCodeR (cl : Cluster) (id : w64) (L : GooseLocalGS GF) (γw : GName) (x : DiskImage) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  iprop(∃ (γb : GName) (xc : CrashNames), WalKeepR.storeBindR γw γb xc ∗ nodeVacantA cl id xc ∗
    Perennial.EtcdGrove.wal.crashImageR cl x.S x.σ)

/-- **The real realization's extra families** (see the module's docstring), at member `i`'s cluster, id and rows,
with the code's handles as parameters. -/
def realExtra [HasExt idIssueExt] (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (CodeW CodeD : GooseLocalGS GF → GName → GName → IProp GF)
    (CodeWF CodeDF : GooseLocalGS GF → GName → GName → Loc → IProp GF)
    (BuiltR : GooseLocalGS GF → Loc → ReqNames → apply.AEnv GF → Loc → NetNames GF → w64 → lease.Mode → GName → IProp GF)
    (WLb : GooseLocalGS GF → GName → Nat → IProp GF) (WB : GooseLocalGS GF → GName → WalAbs → IProp GF) :
    MemberExtra GF where
  ProtoI := realProtoI (memberClD c d bl).γ.cl (memberIdD d i) (memberRowsD c d bl i)
  ProtoX := realProtoX (memberClD c d bl).γ.cl (memberIdD d i) (memberRowsD c d bl i)
  RecRel := recRelSkel
  CodeW := CodeW
  CodeD := CodeD
  CodeR := fun L γw ds => match ds with
    | .image x => realCodeR (memberClD c d bl).γ.cl (memberIdD d i) L γw x
    | .fresh => iprop(True)
  CodeWF := CodeWF
  CodeDF := CodeDF
  BuiltR := BuiltR
  -- (S5, audit #92 7653609944) at the member's snapshot names: the data side emits `srvSnapSd c.γsd γf`
  SD := fun L _ γf j => realSD L (memberDataNU c d bl i).γsd γf j
  CrI := fun L L' => idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L'))
  WLb := WLb
  WB := WB
  -- (I-S; codex-1 #92 7679742562, WAL lead 64) the generation's pending slot with its floor's membership in the
  -- member's registry, which the WAL keeps' conversions into `memberQF` read (`walPreConvR`'s floor)
  PinT := fun L γf => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
    iprop(walPinPend γf ∗ floorMem (memberDataNU c d bl i).γr γf)
  -- (I-W; WAL lead 73) the slot's live shot with a non-empty lower bound of its list name
  HN := fun _ γf => floorNz γf

/-- The realization's protocol state is `raftProtoP` at the rows (E1). -/
theorem realE_protoP (cl : Cluster) (id : w64) (rows : IProp GF) (L : GooseLocalGS GF) (ds : MemberDur) :
    (match ds with
      | .fresh => protoFresh (G := G) cl id rows
      | .image x => realProtoI cl id rows L x) = raftProtoP (hG := ⟨G, L⟩) cl id rows ds := by
  cases ds <;> rfl

/-- **E3 at the real extra families** (`ImgR.Specs.protoCrash`'s statement unfolded at the parts; I-R; K1's `recover`
through `ProtoRel`, `protoRel_skelK`): raft's crashed state over the crashed WAL `w`, with the rows, is the next
generation's protocol state at the facade's state `recRelSkel` relates to the recovered `m`. -/
theorem realE_protoCrash (cl : Cluster) (id : w64) (rows : IProp GF) [Persistent rows] (L L' : GooseLocalGS GF)
    (w : WalAbs) (d : DA) (m : Skel.Model.MemberDur skelP)
    (hm : recover (skelK (GF := GF) cl).P ((skelK (GF := GF) cl).αw w) ((skelK (GF := GF) cl).αd d) = some m) :
    ⊢ realProtoX (G := G) cl id rows L w -∗
      ∃ ds, ⌜recRelSkel ds m⌝ ∗ raftProtoP (hG := ⟨G, L'⟩) cl id rows ds := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  have hrel := protoRel_skelK (GF := GF) cl w d m hm
  unfold realProtoX raftProtoX
  split
  · next hc =>
    rw [hc] at hrel
    iintro ⟨⟨HS, HV⟩, Hrows⟩
    iexists MemberDur.fresh
    simp only [raftProtoP]
    iframe HS HV Hrows
    ipureintro; exact hrel
  · next σ hc =>
    rw [hc] at hrel
    iintro ⟨⟨%S, HD⟩, Hrows⟩
    obtain ⟨D, hD⟩ := hrel S
    iexists MemberDur.image ⟨σ, D, S⟩
    simp only [raftProtoP]
    ihave HD := (show raftDurAt (hG := ⟨G, L⟩) cl id S σ ⊢ raftDurAt (hG := ⟨G, L'⟩) cl id S σ from .rfl) $$ HD
    iframe HD Hrows
    ipureintro; exact hD

end real

section fields
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [go.BasicIntoValInj] [HasExt idIssueExt]
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
  (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (p : BackendPU GF) (lim : w64)
  (CodeW CodeD : GooseLocalGS GF → GName → GName → IProp GF)
    (CodeWF CodeDF : GooseLocalGS GF → GName → GName → Loc → IProp GF)
  (BuiltR : GooseLocalGS GF → Loc → ReqNames → apply.AEnv GF → Loc → NetNames GF → w64 → lease.Mode → GName → IProp GF)
  (WLb : GooseLocalGS GF → GName → Nat → IProp GF) (WB : GooseLocalGS GF → GName → WalAbs → IProp GF)

/-- **E3, `ImgR.Specs.protoCrash`, at the real parts** (I-R; `realE_protoCrash`). -/
theorem realE_protoCrashS :
    ∀ (L L' : GooseLocalGS GF) (w : WalAbs) (dd : DA)
      (m : Skel.Model.MemberDur (ImgR.ofParts (memberParts c d bl i img p lim
        (realExtra c d bl i CodeW CodeD CodeWF CodeDF BuiltR WLb WB)) c d bl i).K.P) (γw γr : GName),
    recover (ImgR.ofParts (memberParts c d bl i img p lim (realExtra c d bl i CodeW CodeD CodeWF CodeDF BuiltR WLb WB)) c d bl i).K.P
      ((ImgR.ofParts (memberParts c d bl i img p lim (realExtra c d bl i CodeW CodeD CodeWF CodeDF BuiltR WLb WB)) c d bl i).K.αw w)
      ((ImgR.ofParts (memberParts c d bl i img p lim (realExtra c d bl i CodeW CodeD CodeWF CodeDF BuiltR WLb WB)) c d bl i).K.αd dd)
      = some m →
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ (ImgR.ofParts (memberParts c d bl i img p lim (realExtra c d bl i CodeW CodeD CodeWF CodeDF BuiltR WLb WB)) c d bl i).ProtoX L w -∗
      ▷ (memberRaftU (ImgR.ofParts (memberParts c d bl i img p lim (realExtra c d bl i CodeW CodeD CodeWF CodeDF BuiltR WLb WB)) c d bl i).cl
          (ImgR.ofParts (memberParts c d bl i img p lim (realExtra c d bl i CodeW CodeD CodeWF CodeDF BuiltR WLb WB)) c d bl i).id ∨
        (ImgR.ofParts (memberParts c d bl i img p lim (realExtra c d bl i CodeW CodeD CodeWF CodeDF BuiltR WLb WB)) c d bl i).RH L γw γr) -∗
      £ 1 ={⊤}=∗
      ∃ ds, ⌜(ImgR.ofParts (memberParts c d bl i img p lim (realExtra c d bl i CodeW CodeD CodeWF CodeDF BuiltR WLb WB)) c d bl i).RecRel ds m⌝ ∗
        (ImgR.ofParts (memberParts c d bl i img p lim (realExtra c d bl i CodeW CodeD CodeWF CodeDF BuiltR WLb WB)) c d bl i).ProtoP L' ds := by
  intro L L' w dd m γw γr hm
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  dsimp only [ImgR.ofParts, memberParts, realExtra] at hm ⊢
  iintro HX - -
  icases realE_protoCrash (G := G) (memberClD c d bl).γ.cl (memberIdD d i) (memberRowsD c d bl i) L L' w dd m hm $$ HX
    with ⟨%ds, %hds, HP⟩
  imodintro
  iexists ds
  isplitr
  · ipureintro; exact hds
  cases ds with
  | fresh =>
    dsimp only
    iapply (show raftProtoP (hG := ⟨G, L'⟩) (memberClD c d bl).γ.cl (memberIdD d i) (memberRowsD c d bl i) .fresh ⊢
      protoFresh (G := G) (memberClD c d bl).γ.cl (memberIdD d i) (memberRowsD c d bl i) from .rfl) $$ HP
  | image x =>
    dsimp only
    iapply (show raftProtoP (hG := ⟨G, L'⟩) (memberClD c d bl).γ.cl (memberIdD d i) (memberRowsD c d bl i) (.image x) ⊢
      realProtoI (G := G) (memberClD c d bl).γ.cl (memberIdD d i) (memberRowsD c d bl i) L' x from .rfl) $$ HP

/-- **E4, `ImgR.Specs.protoRest`, at the real parts** (I-R): raft's durable state, the vacancy and the rows are
global ghost state; `raftProtoP` names no generation but through the rows (`raftProtoP_gen`). -/
theorem realE_protoRestS :
    ∀ (L0 L L' : GooseLocalGS GF) (ds : MemberDur),
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ (ImgR.ofParts (memberParts c d bl i img p lim (realExtra c d bl i CodeW CodeD CodeWF CodeDF BuiltR WLb WB)) c d bl i).ProtoP L0 ds -∗
      crashed (hC := L.goose_crashGS) ={⊤}=∗
      (ImgR.ofParts (memberParts c d bl i img p lim (realExtra c d bl i CodeW CodeD CodeWF CodeDF BuiltR WLb WB)) c d bl i).ProtoP L' ds := by
  intro L0 L L' ds
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  dsimp only [ImgR.ofParts, memberParts, realExtra]
  cases ds with
  | fresh =>
    iintro HP -
    imodintro
    iexact HP
  | image x =>
    iintro HP -
    imodintro
    iapply (show realProtoI (G := G) (memberClD c d bl).γ.cl (memberIdD d i) (memberRowsD c d bl i) L0 x ⊢
      realProtoI (G := G) (memberClD c d bl).γ.cl (memberIdD d i) (memberRowsD c d bl i) L' x from .rfl) $$ HP

/-- I-R. W33 arms the vacancy once. The WAL receives the state and the crash token.
The one-shot mark is independent of the WAL name allocated by the store later. -/
theorem realE_raftOpenS (L : GooseLocalGS GF) (E : CoPset) (x : DiskImage) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    let cl := (memberClD c d bl).γ.cl;
    let id := memberIdD d i;
    ⊢ realProtoI (G := G) cl id (memberRowsD c d bl i) L x ={E}=∗
      ∃ (γr : GName) (xc : CrashNames), raftState cl id x.S ∗ nodeCrashTok cl id xc ∗
        memberRowsD c d bl i ∗ (□ Perennial.EtcdGrove.wal.crashImageR cl x.S x.σ) ∗
        nodeVacantA cl id xc ∗
        (∀ γw, memberRH (G := G) (memberWalLoc (memberNameD d i)) cl id (memberDataNU c d bl i).γsd L γw γr) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  dsimp only [realProtoI, raftProtoP, raftDurAt]
  iintro ⟨⟨HS, HV, #HI⟩, HR⟩
  imod nodeVacant_arm (memberClD c d bl).γ.cl (memberIdD d i) E $$ HV with ⟨%xc, HA, Hct⟩
  imod token_alloc (GF := GF) with ⟨%γr, Ht⟩
  imodintro
  iexists γr, xc
  iframe HS Hct HR
  isplitr
  · imodintro; iexact HI
  isplitl [HA]
  · iexact HA
  · iintro %γw
    unfold memberRH
    iright
    iexact Ht

end fields

end Skel
end etcd_dist
end EtcdGrove
end Perennial
