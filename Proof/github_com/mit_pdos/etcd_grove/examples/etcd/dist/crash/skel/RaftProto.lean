/- Lean-first (no Rocq counterpart).

**Skeleton group E, the raft side (d4, 2026-12-11): raft's protocol state at the member's durable state, and its
K3 obligations E1-E5** (`notes/crash-dev/obligations.md` rows E1-E5; design §1 I-R, §3 "the live representation").

**The developer invariant: I-R, "the WAL is raft's durable state".** The raft loop saves every `Ready`'s `HardState`,
entries and snapshot before it advances (`server/etcdserver/raft.go:268-276` `SaveSnap`/`Save`, `:291` `Sync`, `:359`
`Advance`, fork `ffcd2bf6`), and a restart rebuilds raft's storage from exactly what the WAL reads back
(`bootstrap.go:847-861` `ReadAll`, `:918-927` `MemoryStorage`) and restarts the node from it (`bootstrap.go:646-675`
→ raft `node.go:281` `RestartNode` → `raft.go:439-500` `newRaft`, whose `loadState` panics unless the stored commit is
within the log, `raft.go:2069-2076`, raft `f3888e7`). Raft's proof states what a crashed node's records then satisfy:
`rnDurK_crash.law` (`etcdserver/InvWalCrash.lean`, proved as `rnDurK_crash_law_holds`) gives raft's durable state `S`,
the id's vacancy, and `wal.crashImageR cl S σ` of the records `σ` the kept prefix reads as (`StorageHoldsHF S σ`, the
read's I1-I4, the snapshot's certificate, a committed log `S`'s log agrees with); at the empty records `S` is the
initial state (`raftState_init_of_fresh`, `robust/RaftInitFresh.lean`; raft `bootstrap.go:46-47`: nothing of a first
start is durable before the first `Ready`'s `Save`).

* `raftDurAt` (I-R at an image), `raftProtoP` (E1, `ImgR.ProtoP`: the protocol state at the facade's durable state),
  `raftProtoX` (E1, `ImgR.ProtoX`: raft's crashed durable state over the crashed WAL state, `rnDurK_crash.law`'s post);
* `RaftProtoR R`: a realization whose raft families are these (and whose `RH`/`CodeR` at an image are the rows and
  `raftDurAt`), with the member's rows generation-stable and `RecRel` compatible with `recover` (`ProtoRel`);
* E2 `raftProto_protoOut`/`raftProto_protoIn` (`FreshSpecs.protoOut`/`protoIn`), E3 `raftProto_protoCrash`
  (`ImgR.Specs.protoCrash`), E4 `raftProto_protoRest` (`ImgR.Specs.protoRest`), E5 `raftProto_raftOpen`
  (the raft half of `ImgR.Specs.walOpen` since ledger K1; until then the field `raftOpen`);
* `protoRel_skelK`: `ProtoRel` for the skeleton's maps (`skelK`) at the candidate `RecRel` `recRelSkel` (B11's).

Defs tier: definitions and lemmas, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FacadeFresh
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Maps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage
public import Proof.go_etcd_io.raft.v3.RaftStateExcl
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.RaftInitFresh

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (WalAbs MemberDur DiskImage)
open Perennial.EtcdGrove.Skel.Model (recover recoverD)

/-! ## E1: raft's protocol state at a durable state -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **I-R at an image**: node `id`'s durable state is `S` (`raftState`, exclusive), no node of `id` runs
(`nodeVacant`), and the records `σ` the WAL reads back hold `S` (`wal.crashImageR`: `StorageHoldsHF S σ`, what
`RestartNode`'s `loadState` needs, raft `raft.go:2069-2076`; the read's I1-I4; the records' snapshot certificate; a
committed log `S`'s log agrees with). `rnDurK_crash.law`'s post, and what a restart hands `RestartNode`'s caller
(`bootstrap.go:646-675`). -/
def raftDurAt (cl : Cluster) (id : w64) (S : RaftState) (σ : StorContents) : IProp GF :=
  iprop(raftState cl id S ∗ nodeVacant cl id ∗ Perennial.EtcdGrove.wal.crashImageR cl S σ)

/-- **E1, `ImgR.ProtoP`: the protocol side at the facade's durable state** (I-R; I-F at `.fresh`), with the member's
rows `rows` (F2: persistent facts, its directories and raft's bootstrap facts, which `FreshSpecs.protoOut` reads out of
it):
* `.fresh`: raft's initial state and the vacancy (raft `bootstrap.go:46-47`: a first start's raft state is the initial
  one until its first `Ready` is saved, `server/etcdserver/raft.go:276`);
* `.image x`: I-R at the image's raft state `x.S` and records `x.σ` (`raftDurAt`). -/
def raftProtoP (cl : Cluster) (id : w64) (rows : IProp GF) : MemberDur → IProp GF
  | .fresh => iprop(raftState cl id RaftState.init ∗ nodeVacant cl id ∗ rows)
  | .image x => iprop(raftDurAt cl id x.S x.σ ∗ rows)

/-- **E1, `ImgR.ProtoX`: raft's crashed durable state over the crashed WAL state `w`** (I-R; `rnDurK_crash.law`'s
post, which the WAL keep's crash law hands over, row C10): no `Save` kept (`w.contents? = none`: no WAL, or an unsaved
one), raft's initial state and the vacancy (`raftState_init_of_fresh`); else I-R at the records the kept prefix reads
as, at some durable state `S`. Names no generation. -/
def raftProtoX (cl : Cluster) (id : w64) (w : WalAbs) : IProp GF :=
  match w.contents? with
  | none => iprop(raftState cl id RaftState.init ∗ nodeVacant cl id)
  | some σ => iprop(∃ S, raftDurAt cl id S σ)

/-- **I-R at the blank records is raft's initial state** (`raftState_init_of_fresh`: durable state held by `walFresh`;
ledger 2026-12-11, "K1 reads an all-blank WAL history as fresh"). -/
theorem raftDurAt_fresh (cl : Cluster) (id : w64) (S : RaftState) :
    raftDurAt (GF := GF) cl id S walFresh ⊢ raftState cl id RaftState.init ∗ nodeVacant cl id := by
  unfold raftDurAt Perennial.EtcdGrove.wal.crashImageR
  iintro ⟨HS, Hv, %hf, -⟩
  ihave HS' := raftState_init_of_fresh cl id S hf.1 $$ HS
  icases HS' with ⟨HS, %hS⟩
  subst hS
  iframe HS Hv

/-- Both arms of `raftProtoX` hold a `raftState` of `id` (for `raftState_excl_top`). -/
theorem raftProtoX_raftState (cl : Cluster) (id : w64) (w : WalAbs) :
    raftProtoX (GF := GF) cl id w ⊢ ∃ S, raftState cl id S ∗ True := by
  unfold raftProtoX
  split
  · iintro ⟨HS, -⟩; iexists RaftState.init; iframe HS
  · iintro ⟨%S, HD⟩; iunfold raftDurAt at HD; icases HD with ⟨HS, -⟩; iexists S; iframe HS

end defs

/-! ## The realization's raft families, and `recover` against `RecRel` -/

section real
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **`RecRel` reads K1's recovered state as the facade's** (B11, the part E3 needs; K1's `recover`, design §1): where
the crashed WAL kept no `Save`, K1's recovered state is the facade's `.fresh`; where it kept one, read as `σ`, it is
the facade's image at `σ`, for any raft state and some backend (K1's `recoverD`: the backend `RecoverSnapshotBackend`
opens, `backend.go:109-125`), or, when `σ` is the blank `walFresh` (every `Save` kept wrote nothing; ledger 2026-12-11,
"K1 reads an all-blank WAL history as fresh"), the facade's `.fresh`. -/
def ProtoRel (K : SkelK GF) (RecRel : MemberDur → Skel.Model.MemberDur K.P → Prop) : Prop :=
  ∀ (w : WalAbs) (d : DA) (m : Skel.Model.MemberDur K.P), recover K.P (K.αw w) (K.αd d) = some m →
    match w.contents? with
    | none => RecRel .fresh m
    | some σ => (σ = walFresh ∧ RecRel .fresh m) ∨ ∀ S, ∃ D, RecRel (.image ⟨σ, D, S⟩) m

/-- **A realization whose raft side is E1's** (I-R): its protocol state and raft's crashed state are `raftProtoP` (at
its rows) and `raftProtoX`; raft's handover mark `RH` is the member's rows (what the next generation's protocol state
needs back after a crash, `protoCrash`; ledger 2026-12-11 "`ImgR.raftStart.spec` (skeleton E9)": `raftStart.spec` must then give them); the restart's
code side `CodeR` at an image is I-R at the image (`raftDurAt`: what `RestartNode`'s caller takes, `bootstrap.go:646-675`);
the rows name no generation (F2: directory paths, raft's bootstrap facts; `FreshSpecs.protoIn` needs this); and
`RecRel` agrees with K1's `recover` (`ProtoRel`, B11). -/
structure RaftProtoR (R : ImgR GF) : Prop where
  protoP : ∀ L ds, R.ProtoP L ds = raftProtoP (hG := ⟨G, L⟩) R.cl R.id (R.rows L) ds
  protoX : ∀ L w, R.ProtoX L w = raftProtoX (hG := ⟨G, L⟩) R.cl R.id w
  rh : ∀ L γw γr, R.RH L γw γr = R.rows L
  codeR : ∀ L x, R.CodeR L (.image x) = raftDurAt (hG := ⟨G, L⟩) R.cl R.id x.S x.σ
  rowsGen : ∀ L L', R.rows L ⊢ R.rows L'
  rel : ProtoRel R.K R.RecRel

/-- `raftDurAt` names no generation. -/
theorem raftDurAt_gen (L L' : GooseLocalGS GF) (cl : Cluster) (id : w64) (S : RaftState) (σ : StorContents) :
    raftDurAt (hG := ⟨G, L⟩) cl id S σ = raftDurAt (hG := ⟨G, L'⟩) cl id S σ := rfl

/-- The protocol state names no generation but through its rows. -/
theorem raftProtoP_gen (L L' : GooseLocalGS GF) (cl : Cluster) (id : w64) (r r' : IProp GF) (ds : MemberDur)
    (hr : r ⊢ r') :
    raftProtoP (hG := ⟨G, L⟩) cl id r ds ⊢ raftProtoP (hG := ⟨G, L'⟩) cl id r' ds := by
  cases ds with
  | fresh =>
    show iprop(raftState cl id RaftState.init ∗ nodeVacant cl id ∗ r) ⊢
      iprop(raftState cl id RaftState.init ∗ nodeVacant cl id ∗ r')
    iintro ⟨HS, HV, Hr⟩; iframe HS HV; iapply hr; iexact Hr
  | image x =>
    show iprop(raftDurAt (hG := ⟨G, L⟩) cl id x.S x.σ ∗ r) ⊢ iprop(raftDurAt (hG := ⟨G, L⟩) cl id x.S x.σ ∗ r')
    iintro ⟨HD, Hr⟩; iframe HD; iapply hr; iexact Hr

variable (R : ImgR GF)

/-- **E4, `ImgR.Specs.protoRest`** (I-R; cluster-global): the protocol state crosses a crash at rest. Raft's durable
state and the vacancy are the cluster's ghost state, which no crash touches (raft's `InvApi.lean`: `ownDurGhost`,
`raftIdSlot`); the rows name no generation. -/
theorem raftProto_protoRest (h : RaftProtoR R) (L0 L L' : GooseLocalGS GF) (ds : MemberDur) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ R.ProtoP L0 ds -∗ crashed (hC := L.goose_crashGS) ={⊤}=∗ R.ProtoP L' ds := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  rw [h.protoP, h.protoP]
  iintro HP -
  imodintro
  iapply raftProtoP_gen L0 L' R.cl R.id (R.rows L0) (R.rows L') ds (h.rowsGen L0 L') $$ HP

/-- **E5, the raft half of `ImgR.Specs.walOpen`** (ledger K1; until then the field `raftOpen`; I-R; `bootstrap.go:646-675` `bootstrapRaftFromWAL` → raft `node.go:281`
`RestartNode`): at an image, the protocol state splits into the restart's raft input for the code (`CodeR`, I-R at the
image) and raft's handover mark (the rows). Arming the vacancy and allocating `rnDurInvK` (`rnRestartAllocK.law`) are
the code's, inside `newServer` at the image (G3). -/
theorem raftProto_raftOpen (h : RaftProtoR R) (L : GooseLocalGS GF) (E : CoPset) (x : DiskImage) (γw : GName) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ R.ProtoP L (.image x) ={E}=∗ ∃ γr, R.RH L γw γr ∗ R.CodeR L (.image x) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  rw [h.protoP, h.codeR]
  simp only [h.rh, raftProtoP]
  iintro ⟨HD, Hr⟩
  imodintro
  iexists γw
  iframe HD Hr

/-- **E3, `ImgR.Specs.protoCrash`** (I-R; `rnDurK_crash.law`, through the WAL keep's crash law): raft's crashed state
over the crashed WAL `w` becomes the next generation's protocol state at the facade's state `RecRel` relates to K1's
recovered `m`. One credit strips the later of arm `R`'s raft part: `memberRaftU` (StartNode had not run) is refuted
by `raftState_excl_top` (raft's state is in `ProtoX`); raft's mark gives the rows. Then `ProtoRel`: no `Save` kept is
`.fresh` at raft's initial state; a kept `Save` read as `σ` is the image at `σ` and `ProtoX`'s durable state. -/
theorem raftProto_protoCrash (h : RaftProtoR R) (L L' : GooseLocalGS GF) (w : WalAbs) (d : DA)
    (m : Skel.Model.MemberDur R.K.P) (γw γr : GName) (hm : recover R.K.P (R.K.αw w) (R.K.αd d) = some m) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ R.ProtoX L w -∗ ▷ (memberRaftU R.cl R.id ∨ R.RH L γw γr) -∗ £ 1 ={⊤}=∗
      ∃ ds, ⌜R.RecRel ds m⌝ ∗ R.ProtoP L' ds := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  have hrel := h.rel w d m hm
  have H : ⊢ raftProtoX R.cl R.id w -∗ R.rows L' -∗
      ∃ ds, ⌜R.RecRel ds m⌝ ∗ raftProtoP R.cl R.id (R.rows L') ds := by
    unfold raftProtoX
    split
    · next hc =>
      rw [hc] at hrel
      iintro ⟨HS, HV⟩ Hrows
      iexists MemberDur.fresh
      simp only [raftProtoP]
      iframe HS HV Hrows
      ipureintro; exact hrel
    · next σ hc =>
      rw [hc] at hrel
      iintro ⟨%S, HD⟩ Hrows
      rcases hrel with ⟨rfl, hf⟩ | hrel
      · iexists MemberDur.fresh
        simp only [raftProtoP]
        icases raftDurAt_fresh R.cl R.id S $$ HD with ⟨HS, HV⟩
        iframe HS HV Hrows
        ipureintro; exact hf
      obtain ⟨D, hD⟩ := hrel S
      iexists MemberDur.image ⟨σ, D, S⟩
      simp only [raftProtoP]
      iframe HD Hrows
      ipureintro; exact hD
  rw [h.protoX, h.rh]
  simp only [h.protoP]
  iintro HX Hr Hlc
  imod lc_fupd_elim_later $$ Hlc Hr with Hr
  icases Hr with (HS0 | Hrows)
  · iunfold memberRaftU at HS0
    icases HS0 with ⟨HS0, -⟩
    icases raftProtoX_raftState R.cl R.id w $$ HX with ⟨%S, HS, -⟩
    imod raftState_excl_top R.cl R.id S RaftState.init $$ HS HS0 with Hf
    iexfalso; iexact Hf
  ihave Hrows : R.rows L' $$ [Hrows]
  · iapply h.rowsGen L L'; iexact Hrows
  icases H $$ HX Hrows with ⟨%ds, %hds, HP⟩
  imodintro
  iexists ds
  isplitr
  · ipureintro; exact hds
  iapply raftProtoP_gen L L' R.cl R.id (R.rows L') (R.rows L') ds (by iintro H; iexact H) $$ HP

end real

/-! ## The realization's fields at the skeleton's statements (type checks) -/

section fields
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]

/-- E3-E4 are `ImgR.Specs`' fields `protoCrash`, `protoRest` at a realization whose raft side is E1's (E5 is the raft
half of `walOpen`, ledger K1). -/
theorem imgR_specs_raft (R : ImgR GF) (h : RaftProtoR R) (hS : R.Specs) : R.Specs :=
  { hS with
    protoCrash := fun L L' w d m γw γr hm => raftProto_protoCrash R h L L' w d m γw γr hm
    protoRest := fun L0 L L' ds => raftProto_protoRest R h L0 L L' ds }

end fields

/-! ## `ProtoRel` at the skeleton's maps (B7, B8) -/

section skelRel
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **The candidate `RecRel` at the skeleton's maps** (B11; K1's `MemberDur` against the facade's, through `rsOf` and
`dataOf`, `Maps.lean`): `.fresh` is K1's `fresh`; an image is K1's image of its records and backend. -/
def recRelSkel : MemberDur → Skel.Model.MemberDur skelP → Prop
  | .fresh, m => m = .fresh
  | .image x, m => m = .image (rsOf x.σ) (dataOf x.D)

/-- **`ProtoRel` holds at the skeleton's maps** (B7, B8, B11; K1's `recover`): an unborn or unsaved WAL recovers as
`fresh`; a WAL whose last kept `Save` reads as `σ` recovers as K1's image of `rsOf σ` and of a backend the directory
holds (`db`, or the received image `RecoverSnapshotBackend` opens, `backend.go:109-125`), through `dataOf`. -/
theorem protoRel_skelK (cl : Cluster) : ProtoRel (skelK (GF := GF) cl) recRelSkel := by
  intro w d m hm
  cases w with
  | none =>
    simp only [skelK, walOf, recover] at hm
    cases hm; rfl
  | made md H n =>
    have hm' : recover skelP (.made md (H.map rsOf) n) (dataAOf d) = some m := hm
    simp only [Robust.WalAbs.contents?]
    by_cases hb : Skel.Model.allBlank skelP (H.map rsOf)
    · have e := (Skel.Model.recover_made_of_blank (P := skelP) (md := md) (m := n) (d := dataAOf d) hb).symm.trans hm'
      cases e
      rcases hl : H.getLast? with _ | σ
      · rfl
      · exact .inl ⟨rsOf_blank (hb _ (List.mem_map.2 ⟨σ, List.mem_of_getLast? hl, rfl⟩)), rfl⟩
    have e := (Skel.Model.recover_made_of_notBlank (P := skelP) (md := md) (m := n) (d := dataAOf d) hb).symm.trans hm'
    rw [List.getLast?_map] at e
    rcases hl : H.getLast? with _ | σ
    · rw [hl] at e
      cases e; rfl
    right
    intro S
    rw [hl] at e
    simp only [Option.map_some] at e
    obtain ⟨Dk, hD, rfl⟩ := Option.map_eq_some_iff.1 e
    unfold recoverD at hD
    simp only [dataAOf_db, dataAOf_snaps] at hD
    rcases hdb : d.db with _ | D0
    · simp [hdb] at hD
    · simp only [hdb, Option.map_some] at hD
      split at hD
      · cases hD; exact ⟨D0, rfl⟩
      · obtain ⟨D1, -, rfl⟩ := Option.map_eq_some_iff.1 hD; exact ⟨D1, rfl⟩

end skelRel

/-! ## C10's hand-over: raft's crashed state from `rnDurK_crash.law`

The live WAL's crash law (`rnDurK_crash.law`, `InvWalCrash.lean`; proved as `rnDurK_crash_law_holds`) leaves raft's
durable state `S` that the crashed prefix's read-back `σ` holds, with the id's vacancy, the snapshot certificate and a
committed log the state agrees with: that is `raftDurAt S σ` (I-R: the WAL is raft's durable state), hence
`raftProtoX w'` for the crashed WAL state `w'` whose read-back is `σ` (`raftProtoX_of_durAt`). What is left of C10
(`walLive_crash.spec`) is the WAL side: that `w'` (the live representation's `walAbs` authority tied to the history,
design §3), `WOk`, the receipts and `RestW w'`. -/

section handover
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The crashed WAL state whose read-back is `σ` carries raft's crashed state `raftDurAt S σ` as `raftProtoX`. -/
theorem raftProtoX_of_durAt {cl : Cluster} {id : w64} {S : RaftState} {σ : StorContents} {w : WalAbs}
    (hw : w.contents? = some σ) : raftDurAt (GF := GF) cl id S σ ⊢ raftProtoX (GF := GF) cl id w := by
  iintro HD
  simp only [raftProtoX, hw]
  iexists S
  iexact HD

/-- **The hand-over** (C10, raft's part): `rnDurK_crash.law`'s post, as `raftDurAt` of the crashed prefix's read-back
`σ` (with what the WAL side keeps: the history `Hc` that reads as `σ`, `Φ`, the snapshot durability and the dangling
records' validity), or the stop's take. -/
theorem rnDurK_crash_raftDurAt (hlaw : rnDurK_crash.law (GF := GF)) (γn : SrvRaft) (id : w64) (νk : WalNamesK GF)
    (h : WalH GF) (E : CoPset) (Φ : WalHist → StorContents → IProp GF)
    (hE : ↑rnDurKN ⊆ E) (hE2 : ↑srvClusterN ⊆ E \ ↑rnDurKN) :
    letI := srvStor (GF := GF) γn;
    ⊢ rnDurInvK γn id νk h -∗ isCluster γn.cl srvClusterN -∗ £ 1 -∗ crashed -∗ token νk.tk -∗
      nodeCrashTok γn.cl id νk.x -∗
      (∀ (Hs : WalHist) (n : Nat),
        ⌜n = 0 → snapLone Hs⌝ -∗
        walHistH h Hs true -∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc n) ={E \ ↑rnDurKN}=∗
          walHistH h Hs true ∗
          ∃ j : Nat, ⌜n ≤ j ∧ j ≤ Hs.length⌝ ∗
            ∀ σ : StorContents, ⌜walRead (Hs.take j) = some σ ∧ walCommitLe (Hs.take j) ∧
                walCommitMono (Hs.take j) ∧ walIdxLe (2 ^ 61 - 1) (Hs.take j)⌝ -∗
              Φ (Hs.take j) σ) ={E}=∗
      (∃ (S : RaftState) (σ : StorContents) (Hc : WalHist), Φ Hc σ ∗ raftDurAt γn.cl id S σ ∗
        ⌜walRead Hc = some σ⌝ ∗ walSnapDur νk.sd σ ∗ walDanglingValid γn.cl (γn.snapLoc id) Hc) ∨
      rnTakenK νk := by
  letI := srvStor (GF := GF) γn
  iintro #Hinv #Hcl Hlc #Hcr Htk Hct Hwal
  imod hlaw γn id νk h E Φ hE hE2 $$ Hinv Hcl Hlc Hcr Htk Hct Hwal with
    (⟨%S, %σ, %l, %Hc, HΦ, HS, Hv, %hf, #Hsc, Hsd, Hdv, #Hl⟩ | Ht)
  · imodintro
    ileft
    obtain ⟨hh, hb, hda, hrf, hrd⟩ := hf
    iexists S, σ, Hc
    isplitl [HΦ]
    · iexact HΦ
    isplitl [HS Hv]
    · iunfold raftDurAt
      isplitl [HS]
      · iexact HS
      isplitl [Hv]
      · iexact Hv
      iunfold Perennial.EtcdGrove.wal.crashImageR
      isplitr
      · ipureintro; exact ⟨hh, hrf⟩
      isplitr
      · iexact Hsc
      iexists l
      isplitr
      · iexact Hl
      ipureintro; exact ⟨hb, hda⟩
    isplitr
    · ipureintro; exact hrd
    isplitl [Hsd]
    · iexact Hsd
    iexact Hdv
  · imodintro
    iright
    iexact Ht

end handover

/-! ## The facade's image is pinned to the WAL's read-back (ruling 2)

K1's `RS` keeps everything a restart reads back from the WAL (the hard state, the snapshot's index, term and
configuration, the entries), so `rsOf` is injective on the WAL's read-backs (`walReadFacts`: every `ReadAll` result,
and `wal.crashImageR`'s records), and `recRelSkel` relates an image `x` only to K1's image of `x.σ` itself: the
records `raftDurAt x.S x.σ` speaks of (`CodeR`, E5) are the ones `ReadAll` returns. -/

section pin
variable [GooseExts]

theorem confOf_inj {a b : ConfStateM} (h : confOf a = confOf b) : a = b := by
  have hinj : Function.Injective (fun x : w64 => uint.nat x) := fun x y hxy => uint_nat_inj x y hxy
  obtain ⟨v, l, vo, ln, al⟩ := a
  obtain ⟨v', l', vo', ln', al'⟩ := b
  simp only [confOf, Skel.Model.RSConf.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [List.map_inj_right hinj] at h1 h2 h3 h4
  subst h1 h2 h3 h4 h5
  rfl

/-- **`rsOf` is injective on the WAL's read-backs** (I-R; the WAL's read facts I1, I4: the entries' indices follow
the base, the snapshot is the base's). -/
theorem rsOf_inj {σ σ' : StorContents} (h : walReadFacts σ) (h' : walReadFacts σ') (he : rsOf σ = rsOf σ') :
    σ = σ' := by
  have hinj : ∀ x y : w64, uint.nat x = uint.nat y → x = y := fun x y => uint_nat_inj x y
  obtain ⟨hs, snap, base, ents⟩ := σ
  obtain ⟨hs', snap', base', ents'⟩ := σ'
  simp only [rsOf, Skel.Model.RS.mk.injEq] at he
  obtain ⟨hb, hbt, hsc, -, ht, hv, hc, hent⟩ := he
  simp only [StorContents.b, StorContents.commit] at hb hc
  have hbase : base = base' := by
    obtain ⟨t, i⟩ := base
    obtain ⟨t', i'⟩ := base'
    simp only at hb hbt
    rw [hinj _ _ hb, hinj _ _ hbt]
  have hhs : hs = hs' := by
    obtain ⟨a, b, c⟩ := hs
    obtain ⟨a', b', c'⟩ := hs'
    simp only at ht hv hc
    rw [hinj _ _ ht, hinj _ _ hv, hinj _ _ hc]
  subst hbase hhs
  have hsnap : snap = snap' := by
    obtain ⟨-, -, -, -, hs1⟩ := h
    obtain ⟨-, -, -, -, hs2⟩ := h'
    simp only at hs1 hs2
    rcases hs1 with ⟨hn, -⟩ | ⟨m, hm, hbm⟩ <;> rcases hs2 with ⟨hn', -⟩ | ⟨m', hm', hbm'⟩
    · rw [hn, hn']
    · rw [hn, hm'] at hsc; simp at hsc
    · rw [hm, hn'] at hsc; simp at hsc
    · rw [hm, hm'] at hsc ⊢
      simp only [Option.map_some, Option.some.injEq] at hsc
      have hcs := confOf_inj hsc
      rw [hbm] at hbm'
      obtain ⟨c, i, t⟩ := m
      obtain ⟨c', i', t'⟩ := m'
      simp only [entryID.mk.injEq] at hbm' hcs
      obtain ⟨rfl, rfl⟩ := hbm'
      subst hcs
      rfl
  subst hsnap
  have hents : ents = ents' := by
    apply List.ext_getElem?
    intro j
    have hk := congrFun hent (StorContents.b ⟨hs, snap, base, ents⟩ + 1 + j)
    simp only [StorContents.b] at hk
    have e1 : uint.nat base.index' + 1 + j - uint.nat base.index' - 1 = j := by omega
    simp only [show uint.nat base.index' < uint.nat base.index' + 1 + j from by omega, ↓reduceIte, e1] at hk
    rcases he1 : ents[j]? with _ | e <;> rcases he2 : ents'[j]? with _ | e' <;> rw [he1, he2] at hk
    · exact nomatch (show (none : Option LogEntry) = some (LogEntry.ofEntryM e') from hk)
    · exact nomatch (show some (LogEntry.ofEntryM e) = (none : Option LogEntry) from hk)
    · have hk : LogEntry.ofEntryM e = LogEntry.ofEntryM e' := Option.some.inj hk
      congr 1
      have hi1 := h.1 j e he1
      have hi2 := h'.1 j e' he2
      simp only [StorContents.b] at hi1 hi2
      obtain ⟨tm, ix, ty, dt⟩ := e
      obtain ⟨tm', ix', ty', dt'⟩ := e'
      simp only [LogEntry.ofEntryM, LogEntry.mk.injEq] at hk
      obtain ⟨rfl, rfl, rfl⟩ := hk
      simp only at hi1 hi2
      rw [hinj ix ix' (by omega)]
  rw [hents]

/-- **The facade's image is the WAL's read-back** (B11 at `recRelSkel`; ruling 2): an image `x` related to K1's image
of the records `σ'` a restart reads (`ReadAll`, with its read facts) has `x.σ = σ'`, when `x.σ` has the read facts too
(`raftDurAt`'s `wal.crashImageR`). -/
theorem recRelSkel_pins {x : DiskImage} {σ' : StorContents} {D' : Skel.Model.Data skelP}
    (hr : recRelSkel (.image x) (.image (rsOf σ') D')) (h : walReadFacts x.σ) (h' : walReadFacts σ') :
    x.σ = σ' := by
  simp only [recRelSkel, Skel.Model.MemberDur.image.injEq] at hr
  exact rsOf_inj h h' hr.1.symm

end pin

/-! ## E2: the protocol state at a first start (`FreshSpecs.protoOut`, `protoIn`) -/

section fresh

open Net

set_option warn.classDefReducibility false in
attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

variable (R : ImgR etcdDistGF)

/-- **E2, `FreshSpecs.protoOut`** (I-R, I-F): the protocol state at a first start is raft's initial state, the
vacancy and the rows; the registry is allocated empty (raft's storage registry, `MemStorNamesRec`). -/
theorem raftProto_protoOut (h : RaftProtoR R) (L : GooseLocalGS etcdDistGF) (E : CoPset) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    (⊢ R.ProtoP L .fresh ={E}=∗ raftState R.cl R.id RaftState.init ∗ nodeVacant R.cl R.id ∗
      (∃ γr : GName, ghostMapAuth γr 1 (∅ : GMap Loc MemStorNamesRec)) ∗ R.rows L) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
  rw [h.protoP]
  simp only [raftProtoP]
  iintro ⟨HS, HV, Hr⟩
  imod (ghost_map_alloc_empty (GF := etcdDistGF) (K := Loc) (V := MemStorNamesRec)) with ⟨%γr, Ha⟩
  imodintro
  iframe HS HV Hr
  iexists γr
  iexact Ha

/-- **E2, `FreshSpecs.protoIn`** (I-R, I-F): raft's initial state, the vacancy and the rows are the protocol state at
a first start, in any generation (the rows name none, `RaftProtoR.rowsGen`). -/
theorem raftProto_protoIn (h : RaftProtoR R) (L L' : GooseLocalGS etcdDistGF) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    (⊢ R.rows L -∗ raftState R.cl R.id RaftState.init -∗ nodeVacant R.cl R.id ={⊤}=∗ R.ProtoP L' .fresh) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
  rw [h.protoP]
  iintro Hr HS HV
  imodintro
  iapply raftProtoP_gen L L' R.cl R.id (R.rows L) (R.rows L') .fresh (h.rowsGen L L')
  simp only [raftProtoP]
  iframe HS HV Hr

/-- E2 are `FreshSpecs`' fields `protoOut`, `protoIn` at a realization whose raft side is E1's. -/
theorem freshSpecs_raft (h : RaftProtoR R) (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (hF : FreshSpecs R c d bl i) : FreshSpecs R c d bl i :=
  { hF with
    protoOut := fun L E => raftProto_protoOut R h L E
    protoIn := fun L L' => raftProto_protoIn R h L L' }

end fresh

end Skel
end etcd_dist
end EtcdGrove
end Perennial
