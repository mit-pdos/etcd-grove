/-
The contexts bbolt's internal specs are stated over (U0b of `notes/bbolt-proof-plan.md`; design
§4.2, "the frozen shared contracts"): what a writer's internal function runs over (`wtxW`, or
`wtxLost` after a failed remap), the database side a writer holds in `Commit` (`wdbW`), a
transaction ready to close (`wtxEnd`), a reader with its view exposed (`rdTxK`), the statistics'
token (`statsTok`), and the database's parameters as one record (`BC`).

The lemma statements are the accessors the units share (the view's cells, the writer's heap
objects) and the unfolding of a writer's `boltTx` into `wtxW` and of a reader's `rdTx` into
`rdTxK`; each docstring names the unit that proves it.
-/
module

public import Proof.go_etcd_io.bbolt.Inv.Tx
public import Proof.go_etcd_io.bbolt.Model.WOps
public import Proof.go_etcd_io.bbolt.internal.common.Lemmas.Bytes

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI go_etcd_io.bbolt go_etcd_io.bbolt.internal.common

/-- **A database's parameters** (what `isBoltCoreP` takes): its decoded names, the client's
namespace, its location, its file's path (the name `db.path` and the `*os.File` hold) and inode
(what the file extension's resources are keyed by), its statistics pointer and its receipts'
base. -/
structure BC where
  B : BNs
  N : Namespace
  db : Loc
  p : BFile
  sp : Loc
  t0 : Nat

section loansPure
variable [GooseExts]

/-! ### The loan ledger's name clause kept (R6) -/

/-- Every value source of a node's entries is the ledger `g`'s. -/
def srcsAt (g : GName) (ws : List WEntry) : Prop := ∀ w ∈ ws, srcAt g w.vs

theorem loansAt_node {g : GName} {bs : GMap Loc BRec} (h : loansAt g bs) {bl : Loc} {B : BRec}
    {l : Loc} {rn : NRec} (hB : bs !! bl = some B) (hr : B.ns !! l = some rn) : srcsAt g rn.ws :=
  h bl B l rn hB hr

/-- A bucket's record whose nodes' loans are the ledger's. -/
theorem loansAt_setBkt {g : GName} {X : WX} (h : loansAt g X.t.bs) (bl : Loc) (B' : BRec)
    (hB : ∀ l rn, B'.ns !! l = some rn → srcsAt g rn.ws) : loansAt g (X.setBkt bl B').t.bs := by
  intro bl' B l rn hB' hr
  simp only [WX.setBkt] at hB'
  by_cases he : bl = bl'
  · subst he; rw [GMap.lookup_insert] at hB'; cases hB'; exact hB l rn hr
  · rw [GMap.lookup_insert_ne _ _ he] at hB'; exact h bl' B l rn hB' hr

/-- A node's record whose loans are the ledger's. -/
theorem loansAt_setNode {g : GName} {X : WX} (h : loansAt g X.t.bs) (bl l : Loc) (rn : NRec)
    (hr : srcsAt g rn.ws) : loansAt g (X.setNode bl l rn).t.bs := by
  unfold WX.setNode
  split
  · exact h
  · rename_i B hB
    refine loansAt_setBkt h bl _ fun l' rn' hl' => ?_
    by_cases he : l = l'
    · subst he; rw [GMap.lookup_insert] at hl'; cases hl'; exact hr
    · rw [GMap.lookup_insert_ne _ _ he] at hl'; exact h bl B l' rn' hB hl'

/-- A remap keeps the ledger's name clause (a loan is no view source). -/
theorem loansAt_rebase {g : GName} {X : WX} (h : loansAt g X.t.bs) (b : Loc) :
    loansAt g (X.rebase b).t.bs := by
  intro bl B l rn hB hr w hw
  simp only [WX.rebase, GMap.lookup_fmap] at hB
  cases hB0 : X.t.bs !! bl with
  | none => simp [hB0] at hB
  | some B0 =>
    simp only [hB0, Option.map_some, Option.some.injEq] at hB
    subst hB
    simp only [BRec.unview, GMap.lookup_fmap] at hr
    cases hr0 : B0.ns !! l with
    | none => simp [hr0] at hr
    | some rn0 =>
      simp only [hr0, Option.map_some, Option.some.injEq] at hr
      subst hr
      simp only [List.mem_map] at hw
      obtain ⟨w0, hw0, rfl⟩ := hw
      have h0 := h bl B0 l rn0 hB0 hr0 w0 hw0
      revert h0
      cases w0.vs <;> simp [Src.unview, srcAt]

/-- Every entry of `ws` is one of a node of `B` (a rebalance's new records: `nsFrom`). -/
def wsFrom (B : BRec) (ws : List WEntry) : Prop := ∀ w ∈ ws, ∃ l rn, B.ns !! l = some rn ∧ w ∈ rn.ws

/-- Every node record of `ns` has entries of nodes of `B`. -/
def nsFrom (B : BRec) (ns : GMap Loc NRec) : Prop := ∀ l rn, ns !! l = some rn → wsFrom B rn.ws

theorem wsFrom_node {B : BRec} {l : Loc} {rn : NRec} (hr : B.ns !! l = some rn) (ws : List WEntry)
    (h : ∀ w ∈ ws, w ∈ rn.ws) : wsFrom B ws := fun w hw => ⟨l, rn, hr, h w hw⟩

theorem wsFrom_append {B : BRec} {ws ws' : List WEntry} (h : wsFrom B ws) (h' : wsFrom B ws') :
    wsFrom B (ws ++ ws') := fun w hw => by
  rcases List.mem_append.1 hw with hw | hw
  · exact h w hw
  · exact h' w hw

theorem nsFrom_self (B : BRec) : nsFrom B B.ns := fun l rn hr => wsFrom_node hr rn.ws fun _ h => h

theorem nsFrom_insert {B : BRec} {ns : GMap Loc NRec} (h : nsFrom B ns) (l : Loc) (rn : NRec)
    (hr : wsFrom B rn.ws) : nsFrom B (ns.insert l rn) := fun l' rn' hl => by
  by_cases he : l = l'
  · subst he; rw [GMap.lookup_insert] at hl; cases hl; exact hr
  · rw [GMap.lookup_insert_ne _ _ he] at hl; exact h l' rn' hl

theorem nsFrom_delete {B : BRec} {ns : GMap Loc NRec} (h : nsFrom B ns) (l : Loc) :
    nsFrom B (GMap.delete l ns) := fun l' rn' hl => by
  by_cases he : l = l'
  · subst he; rw [GMap.lookup_delete] at hl; cases hl
  · rw [GMap.lookup_delete_ne _ he] at hl; exact h l' rn' hl

theorem nsFrom_fmap {B : BRec} {ns : GMap Loc NRec} (h : nsFrom B ns) (f : NRec → NRec)
    (hf : ∀ x, (f x).ws = x.ws) : nsFrom B (GMap.fmap f ns) := fun l rn hl => by
  rw [GMap.lookup_fmap] at hl
  cases h0 : ns !! l with
  | none => rw [h0] at hl; cases hl
  | some x =>
    rw [h0] at hl; cases hl; rw [hf]; exact h l x h0

/-- A bucket's new record whose nodes' entries are its old nodes' keeps the ledger's clause. -/
theorem loansAt_setBkt_from {g : GName} {X : WX} (h : loansAt g X.t.bs) {bl : Loc} {B : BRec}
    (hB : X.t.bs !! bl = some B) (B' : BRec) (hf : nsFrom B B'.ns) :
    loansAt g (X.setBkt bl B').t.bs :=
  loansAt_setBkt h bl B' fun l rn hr w hw => by
    obtain ⟨l0, rn0, hr0, hw0⟩ := hf l rn hr w hw
    exact loansAt_node h hB hr0 w hw0

end loansPure

section ctx
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The core of the database `K` (persistent). -/
def BC.core (K : BC) : IProp GF := isBoltCoreP K.B K.N K.db K.p K.sp K.t0

/-- The full database `K` (persistent). -/
def BC.full (K : BC) : IProp GF := isBoltP K.B K.N K.db K.p K.sp K.t0

instance BC.core_persistent (K : BC) : Persistent (K.core (GF := GF)) := by
  unfold BC.core; infer_instance

instance BC.full_persistent (K : BC) : Persistent (K.full (GF := GF)) := by
  unfold BC.full isBoltP; infer_instance

/-- **The database's file's crash invariant**, if any, and its namespace's disjointness from OsFs's
(what the file operations' specs over `bMeta` take, `Inv/BFileOps.lean`). -/
theorem BC.core_bfile (K : BC) : K.core (GF := GF) ⊢ bCsInv K.p ∗ ⌜bNsOk K.p⌝ :=
  isBoltCoreP_bfile K.B K.N K.db K.p K.sp K.t0

/-- **The database's file's mode** (`bMode`, W1). -/
theorem BC.core_mode (K : BC) : K.core (GF := GF) ⊢ bMode K.B.bq K.B.cn K.N K.db K.p :=
  isBoltCoreP_mode K.B K.N K.db K.p K.sp K.t0

/-- **Crash mode's facts** from the core: the file system does not fail, the crash invariant's
namespace is outside `pagesInv`'s, and the sync options are off. -/
theorem BC.core_crash (K : BC) : K.core (GF := GF) ⊢
    ⌜K.p.cs ≠ none → FsNoErr⌝ ∗
    ⌜∀ c, K.p.cs = some c → (↑c.N : CoPset) ⊆ ⊤ \ ↑(pagesN K.N)⌝ ∗ bSyncs K.db K.p := by
  iintro #Hc
  ihave #Hm := BC.core_mode K $$ Hc
  unfold bMode
  cases hc : K.p.cs with
  | none =>
    isplitl
    · ipureintro; exact fun h => absurd rfl h
    isplitl
    · ipureintro; intro c h; cases h
    iapply bSyncs_none hc
  | some c =>
    dsimp only
    icases Hm with ⟨%hcn, -, #Hs, -⟩
    isplitl
    · ipureintro; exact fun _ => hcn.2.2
    isplitl
    · ipureintro
      intro c' h
      cases h
      rw [hcn.2.1]
      intro x hx
      exact CoPset.in_diff.2 ⟨CoPset.subseteq_top x hx, fun hp =>
        ndot_ne_disjoint K.N (show "crash" ≠ "pages" by decide) x ⟨hx, hp⟩⟩
    iexact Hs

/-- **A live transaction's token for its statistics** (`txsInv` holds them; `TxStats`'s atomic
methods need it): with `m = true` a share `q` of its `ex` token (a holder of a fraction of
`boltTx`); with `m = false` its exclusive part's `done` half (the holder of `txExcl`, inside
`Commit`, `Rollback` and `DeleteBucket`; `q` unused). -/
def statsTok (r : TxReg) (m : Bool) (q : Qp) : IProp GF :=
  if m then ghostVar r.n.ex q () else ghostVar r.n.done (1 : Qp).half false

/-- The writer's state but the view's cells and its mapping fields' quarter: the database's core,
its registration, its heap `X` at `1`, its handles' fills, its handle registry (auth and fragments, `hdlAuth`) and node registry's
auth, `tx.db`'s share, the view's `viewOf`, its statistics' token (mode `m`) and (R6) its loan
ledger with its records' loans (`loanL`, `Inv/LoanDefs.lean`); its meta
copy at a positive address (maintainer 13: `writeMeta`'s premise; `Tx.init` allocates it, and
Go's allocation gives a positive address, `struct_wp_alloc_pos`). -/
def wtxCore (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (X : WX) : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ K.core ∗
    ⌜r.db = K.db ∧ r.rw = true ∧ tx ≠ null ∧ X.t.t.managed' = false ∧
      txRoot (GF := GF) tx ≠ null ∧ 0 < X.t.t.meta'.addr⌝ ∗ reg tx K.B r ∗
    wtxHeap tx (DFrac.own 1) X ∗ fills X.handles (DFrac.own 1) ∗
    hdlAuth r 1 X.handles ∗ nlAuth r 1 X.nloc ∗
    tx.[Tx, go!"db"] ↦{DFrac.own (txDbQ 1)} r.db ∗ viewBase r X.v ∗ statsTok r m 1 ∗
    loanL r.n.loan 1 X.t.bs)

/-- **The writer's working state** (U0b): what a writer's internal functions run over, from its
operations through `Commit`'s rebalance and spill. It is `wtxFrac` at `1` without its facts
(which `rebalance` and `spill` break and re-establish) and without the committed data's quarter,
plus the core and the statistics' token: `wtxCore`, the base view's cells at `wq`, and the
mapping fields' writer quarter, mapped at the view's base, every page of the view inside the
mapping (so that `Tx.page` of a view page meets `id·4096 < 0xFFFFFFFFFFFF`, with `mapFields`'
length bound: `pageIdx_lt_maxMap`; a page of `tx.pages` needs no bound). -/
def wtxW (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (X : WX) : IProp GF :=
  iprop(wtxCore K tx r m X ∗ viewCells wq X.v ∗
    ∃ l : Nat, mapFields r.db (DFrac.own (1 : Qp).half.half) (some (X.v.base, l) : MapSt) ∗
      ⌜∀ id pg, X.v.pages !! id = some pg → (id + 1) * 4096 ≤ l⌝)

/-- **The writer's core at fraction `q`** (U6w): `wtxCore` with its heap, fills, registries'
auths, `tx.db`'s share and statistics' token at `q` (a holder of a fraction of a writer's
`boltTx`; at `q = 1` it is `wtxCore`, `wtxCoreQ_one`). -/
def wtxCoreQ (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (q : Qp) (X : WX) : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ K.core ∗
    ⌜r.db = K.db ∧ r.rw = true ∧ tx ≠ null ∧ X.t.t.managed' = false ∧
      txRoot (GF := GF) tx ≠ null ∧ 0 < X.t.t.meta'.addr⌝ ∗ reg tx K.B r ∗
    wtxHeap tx (DFrac.own q) X ∗ fills X.handles (DFrac.own q) ∗
    hdlAuth r q X.handles ∗ nlAuth r q X.nloc ∗
    tx.[Tx, go!"db"] ↦{DFrac.own (txDbQ q)} r.db ∗ viewBase r X.v ∗ statsTok r m q ∗
    loanL r.n.loan q X.t.bs)

theorem loanL_rebase {g : GName} {q : Qp} (X : WX) (b : Loc) :
    loanL (GF := GF) g q X.t.bs ⊢ loanL g q (X.rebase b).t.bs := by
  iintro Hl
  icases loanL_loansAt g q X.t.bs $$ Hl with ⟨%h, Hl⟩
  iapply loanL_congr g q _ _ (loansAt_rebase h b) $$ Hl

/-- The ledger over a node's new record, whose loans are the ledger's given the old ones'. -/
theorem loanL_setNode {g : GName} {q : Qp} {X : WX} (bl l : Loc) (rn : NRec)
    (hr : loansAt g X.t.bs → srcsAt g rn.ws) :
    loanL (GF := GF) g q X.t.bs ⊢ loanL g q (X.setNode bl l rn).t.bs := by
  iintro Hl
  icases loanL_loansAt g q X.t.bs $$ Hl with ⟨%h, Hl⟩
  iapply loanL_congr g q _ _ (loansAt_setNode h bl l rn (hr h)) $$ Hl

/-- The ledger over a node's new record with the old record's entries. -/
theorem loanL_setNode_ws {g : GName} {q : Qp} {X : WX} {bl l : Loc} {B : BRec} {rn : NRec}
    (hB : X.t.bs !! bl = some B) (hr : B.ns !! l = some rn) (rn' : NRec) (hws : rn'.ws = rn.ws) :
    loanL (GF := GF) g q X.t.bs ⊢ loanL g q (X.setNode bl l rn').t.bs :=
  loanL_setNode bl l rn' fun h => by rw [hws]; exact loansAt_node h hB hr

/-- The statistics' token and the ledger, its name clause moved to new buckets. -/
theorem stl_congr (r : TxReg) (m : Bool) (q : Qp) (bs bs' : GMap Loc BRec)
    (h : loansAt r.n.loan bs') :
    statsTok (GF := GF) r m q ∗ loanL r.n.loan q bs ⊢ statsTok r m q ∗ loanL r.n.loan q bs' := by
  iintro ⟨Hs, Hl⟩
  iframe Hs
  iapply loanL_congr r.n.loan q bs bs' h $$ Hl

/-- The ledger's name clause, out of the statistics' token and the ledger. -/
theorem stl_loansAt (r : TxReg) (m : Bool) (q : Qp) (bs : GMap Loc BRec) :
    statsTok (GF := GF) r m q ∗ loanL r.n.loan q bs ⊢
      ⌜loansAt r.n.loan bs⌝ ∗ (statsTok r m q ∗ loanL r.n.loan q bs) := by
  iintro ⟨Hs, Hl⟩
  icases loanL_loansAt r.n.loan q bs $$ Hl with ⟨%h, Hl⟩
  iframe
  ipureintro; exact h

/-- The statistics' token and the ledger moved to records whose buckets are `X`'s with a node's
new record, whose loans are the ledger's given the old ones'. -/
theorem stl_setNode (r : TxReg) (m : Bool) (q : Qp) {X : WX} (X' : WX) (bl l : Loc) (rn : NRec)
    (hr : loansAt r.n.loan X.t.bs → srcsAt r.n.loan rn.ws) (hX : X'.t.bs = (X.setNode bl l rn).t.bs) :
    statsTok (GF := GF) r m q ∗ loanL r.n.loan q X.t.bs ⊢ statsTok r m q ∗ loanL r.n.loan q X'.t.bs := by
  iintro Hs
  icases stl_loansAt r m q X.t.bs $$ Hs with ⟨%h, Hs⟩
  iapply stl_congr r m q X.t.bs X'.t.bs (by rw [hX]; exact loansAt_setNode h bl l rn (hr h)) $$ Hs

/-- `stl_setNode` with the old record's entries. -/
theorem stl_setNode_ws (r : TxReg) (m : Bool) (q : Qp) {X : WX} (X' : WX) {bl l : Loc} {B : BRec}
    {rn : NRec} (hB : X.t.bs !! bl = some B) (hr : B.ns !! l = some rn) (rn' : NRec)
    (hws : rn'.ws = rn.ws) (hX : X'.t.bs = (X.setNode bl l rn').t.bs) :
    statsTok (GF := GF) r m q ∗ loanL r.n.loan q X.t.bs ⊢ statsTok r m q ∗ loanL r.n.loan q X'.t.bs :=
  stl_setNode r m q X' bl l rn' (fun h => by rw [hws]; exact loansAt_node h hB hr) hX

/-- The statistics' token and the ledger moved to records with a node whose entries are its old
ones or of the ledger (a put's: `wsPutAt`). -/
theorem stl_setNode_sub (r : TxReg) (m : Bool) (q : Qp) {X : WX} (X' : WX) {bl l : Loc} {B : BRec}
    {rn : NRec} (hB : X.t.bs !! bl = some B) (hr : B.ns !! l = some rn) (rn' : NRec)
    (hws : ∀ w ∈ rn'.ws, w ∈ rn.ws ∨ srcAt r.n.loan w.vs)
    (hX : X'.t.bs = (X.setNode bl l rn').t.bs) :
    statsTok (GF := GF) r m q ∗ loanL r.n.loan q X.t.bs ⊢ statsTok r m q ∗ loanL r.n.loan q X'.t.bs :=
  stl_setNode r m q X' bl l rn' (fun h w hw => by
    rcases hws w hw with h' | h'
    · exact loansAt_node h hB hr w h'
    · exact h') hX

/-- The statistics' token and the ledger moved to records whose buckets are `X`'s with a bucket's
new record of the same nodes. -/
theorem stl_setBkt_ns (r : TxReg) (m : Bool) (q : Qp) {X : WX} (X' : WX) {bl : Loc} {B : BRec}
    (hB : X.t.bs !! bl = some B) (B' : BRec) (hns : B'.ns = B.ns)
    (hX : X'.t.bs = (X.setBkt bl B').t.bs) :
    statsTok (GF := GF) r m q ∗ loanL r.n.loan q X.t.bs ⊢ statsTok r m q ∗ loanL r.n.loan q X'.t.bs := by
  iintro Hs
  icases stl_loansAt r m q X.t.bs $$ Hs with ⟨%h, Hs⟩
  iapply stl_congr r m q X.t.bs X'.t.bs (by
    rw [hX]; exact loansAt_setBkt h bl B' fun l rn hr => by rw [hns] at hr; exact loansAt_node h hB hr) $$ Hs

/-- The statistics' token and the ledger moved to records with the same buckets. -/
theorem stl_same (r : TxReg) (m : Bool) (q : Qp) {X : WX} (X' : WX) (hX : X'.t.bs = X.t.bs) :
    statsTok (GF := GF) r m q ∗ loanL r.n.loan q X.t.bs ⊢ statsTok r m q ∗ loanL r.n.loan q X'.t.bs := by
  rw [hX]

/-- **The writer's working state at fraction `q`** (U6w, "Writer reads at a fraction" of
`notes/bbolt-proof-plan.md`): `wtxW` with `wtxCoreQ` at `q`, the view's cells at `q · wq` and the
mapping fields at `q · ¼`; what the writer's read-only internal specs run over (a fraction of a
writer's `boltTx`, `boltTxDef_wtxWQ`). At `q = 1` it is `wtxW` (`wtxWQ_one`). -/
def wtxWQ (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (q : Qp) (X : WX) : IProp GF :=
  iprop(wtxCoreQ K tx r m q X ∗ viewCells (QpMul q wq) X.v ∗
    ∃ l : Nat, mapFields r.db (DFrac.own (QpMul q (1 : Qp).half.half)) (some (X.v.base, l) : MapSt) ∗
      ⌜∀ id pg, X.v.pages !! id = some pg → (id + 1) * 4096 ≤ l⌝)

private theorem QpMul_one_left_w (q : Qp) : QpMul 1 q = q :=
  Subtype.ext (by simp [QpMul])

theorem wtxCoreQ_one (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (X : WX) :
    wtxCoreQ (GF := GF) K tx r m 1 X = wtxCore K tx r m X := rfl

/-- **At `q = 1`, `wtxWQ` is `wtxW`.** -/
theorem wtxWQ_one (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (X : WX) :
    wtxWQ (GF := GF) K tx r m 1 X = wtxW K tx r m X := by
  unfold wtxWQ wtxW
  simp only [QpMul_one_left_w, wtxCoreQ_one]

/-- **The writer's state after a failed remap** (the mapping lost, design §4.2): `wtxCore`, no
view cells, the mapping fields' quarter unmapped. -/
def wtxLost (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (X : WX) : IProp GF :=
  iprop(wtxCore K tx r m X ∗ mapFields r.db (DFrac.own (1 : Qp).half.half) (none : MapSt))

/-- The live writer's txid, the next after the committed state's (`tx.meta.txid`). -/
def WDb.wtxid (w : WDb) : w64 := W64 ((w.C.txid + 1 : Nat) : Int)

/-- The writer side with the freelist `fl`. -/
def WDb.withFl (w : WDb) (fl : FLPg) : WDb := { w with fl := fl }

/-- **The writer's database side in `Commit`** (its exclusive part's `wdbLive`, with its facts):
the store's writer state live on the view `v`, which is the committed state `w.C`'s at the
mapping. -/
def wdbW (K : BC) (tx : Loc) (v : View) (w : WDb) : IProp GF :=
  iprop(wdbLive K.B K.db K.p K.sp K.t0 tx (wLive v w.C) w ∗
    ⌜wdbOK w ∧ w.ms = some (v.base, mapLen w.ms) ∧ v = View.ofC v.base w.C⌝)

/-- The writer's database side after a failed remap: no mapping, its view returned (parked). -/
def wdbLost (K : BC) (tx : Loc) (v : View) (w : WDb) : IProp GF :=
  iprop(wdbLive K.B K.db K.p K.sp K.t0 tx (some v, some (w.C.txid + 1), false, false) w ∗
    ⌜wdbOK w ∧ w.ms = none⌝)

/-- **A write transaction ready to close** (`Tx.close`'s pre, design §4.2's three cases: before
the publish, after it, after a failed remap): the full database, the writer's records (mapped or
not), its database side live with the store's writer state `ws`, its exclusive part's other
contents (the locked `rwlock`, the writer side's half of the closed flag, which `rwR`'s idle
branch takes back, both halves of its agreed state), and the data's quarter of
the committed state `w.C` (the new one after the publish); `wdbOK w`, and (batch 34) the records'
`writable` flag (`close` branches on it) and their root bucket (`close` writes `tx.root` whole). -/
def wtxEnd (K : BC) (tx : Loc) (r : TxReg) (X : WX) (ws : WSt) (w : WDb) : IProp GF :=
  iprop(K.full ∗ (wtxW K tx r false X ∨ wtxLost K tx r false X) ∗
    wdbLive K.B K.db K.p K.sp K.t0 tx ws w ∗ sync.ownMutex K.B.rwl K.db.[DB, go!"rwlock"] ∗
    ghostVar K.B.cls (1 : Qp).half false ∗
    (∃ c : TxViewC, ghostVar r.n.v 1 (c, TxX.wr X)) ∗
    ghostVar K.B.st (1 : Qp).half.half (treeData w.C, w.C.txid) ∗
    ⌜wdbOK w ∧ X.t.t.writable' = true ∧ (X.t.bs !! X.rl).isSome⌝)

/-- **A reader with its view `v`** (`rdTx` with its parameters fixed: the database `K`, the view
`v`): what the read path's internal specs over readers are stated over (`rdTx_rdTxK`). -/
def rdTxK (K : BC) (tx : Loc) (src : PairSrc) (q : Qp) (T : TxView) (v : View) : IProp GF :=
  iprop(∃ (r : TxReg) (c : TxViewC) (mv : Meta) (k : Nat),
    ⌜T = TxView.ofC c ∧ r.db = K.db ∧ r.rw = false ∧ r.src = src⌝ ∗ reg tx K.B r ∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ K.core ∗
    ghostVar r.n.v q.half (c, TxX.rd v mv k) ∗ ghostVar r.n.ex q () ∗
    rtxFrac K.B tx r q T v mv k ∗
    (if src = .loan then threadPool.isThreadPoolL (poolN K.N) K.B.lvl K.B.pool (rdPair K.B K.db K.sp)
     else ghostVar K.B.spr q.half (some k)))

/-- Bytes at `p` (a page, an inline page) from the source `src`: in a page of the view `v`, or
persistent heap bytes (never stale). -/
def srcLoc (v : View) (p : Loc) (src : Src) (bs : List w8) : IProp GF :=
  match src with
  | .view => iprop(⌜inViewLoc v p bs⌝)
  | .own _ => iprop(bytesPointsto p DFrac.discard bs)
  | .stale => iprop(False)
  | .loan _ _ => iprop(False)

/-- What a reader's pair source gives back at its close: the caller's `levelTok K.B.lvl` for a pool
loan, the spare pair itself. -/
def pairBack (K : BC) : PairSrc → IProp GF
  | .loan => levelTok K.B.lvl
  | .spare => sparePair K.B K.db K.sp

/-- A remap's effect on the writer side (`DB.mmap` through `DB.allocate`): the committed state,
freelist and slots' bytes kept; the mapping, the file's maps and the `W` slots the new mapping's. -/
def wdbRemap (w w' : WDb) : Prop :=
  w'.C = w.C ∧ w'.fl = w.fl ∧ w'.fli = w.fli ∧ w'.f = w.f ∧ w'.fd = w.fd ∧
  w'.m.size = w.m.size ∧ ∀ s, s ∈ w.W → s ∈ w'.W ∧ w'.wb s = w.wb s

/-- **`dereference`'s effect** (`tx.root.dereference()`): every live node's keys and values
copied to the heap (the coverage contract, `derefOK`), by data unchanged; nothing else
(`derefStep`, batch 12: so that the records' structure, which `allocate`'s premises
`derefPre`/`liveReach` are about, is known after a remap). -/
def derefRel (X X' : WX) : Prop :=
  derefOK X' ∧ X'.v = X.v ∧ X'.live = X.live ∧ X'.handles = X.handles ∧ X'.nloc = X.nloc ∧
  X'.rl = X.rl ∧ X'.t.mv = X.t.mv ∧ X'.t.pm = X.t.pm ∧ X'.t.bufs = X.t.bufs ∧
  (∀ bl l, (X'.node bl l).map (fun r => (r.ws.map wDat, r.key, r.nv.pgid', r.nv.isLeaf')) =
    (X.node bl l).map (fun r => (r.ws.map wDat, r.key, r.nv.pgid', r.nv.isLeaf'))) ∧
  (∀ bl pid, (ltree X' bl pid).map (fun x => (x.1, x.2.map wDat)) =
    (ltree X bl pid).map (fun x => (x.1, x.2.map wDat))) ∧
  wtxData X' = wtxData X ∧ (wOK X → wOK X') ∧ derefStep X X'

/-- **`tx.allocate(count)`'s success** for the writer's txid `txid`, from `X` (writer side's
freelist `fl`) to `X'` (`fl'`): the page `id` from the freelist (`fl.canAlloc`, the high-water
mark unchanged) or at the high-water mark (which grows by `count`), in the buffer `p`; possibly
after a remap, before which `dereference` ran (`derefRel`, the coverage contract), the records
re-based on the new mapping. -/
def allocRes (X X' : WX) (fl fl' : FLPg) (txid : w64) (count : Nat) (p : Loc) (id : w64) :
    Prop :=
  0 < count ∧ p ≠ null ∧
  ∃ Xr, (Xr = X ∨ ∃ Xd b, derefRel X Xd ∧ Xr = Xd.rebase b) ∧
    ((fl.canAlloc id count ∧ fl' = fl.alloc txid id count ∧
        X' = Xr.addPage id p count X.t.mv.pgid') ∨
     (id = X.t.mv.pgid' ∧ fl' = fl ∧ id.toNat + count < 2 ^ 62 ∧
        X' = Xr.addPage id p count (id + W64 (count : Int))))

-- `allocate` keeps its own premises: U9c's `allocRes_derefPre'` and `derefRel_rebase_derefPre'`
-- (`Spill/AllocDeref`, proved, with `objsDisj X.t`: batch 27; the stubs here were false without it).

/-- **`DB.grow`'s effect on the writer side**: the file's size grows (or stays), the bytes of
its whole pages kept (batch 30: a slot reaching past the old end is zeroed there by `Truncate`);
nothing else changes (the new slots inside the mapping become `W` slots). -/
def wdbGrown (w w' : WDb) : Prop :=
  w'.C = w.C ∧ w'.fl = w.fl ∧ w'.ms = w.ms ∧ w'.fli = w.fli ∧ w'.f = w.f ∧ w'.fd = w.fd ∧
  w'.junk = w.junk ∧ w'.m.maps = w.m.maps ∧ w.m.size ≤ w'.m.size ∧
  ∀ s, s ∈ w.W → s ∈ w'.W ∧ (4096 * (s + 1) ≤ w.m.size → w'.wb s = w.wb s)

/-! ## Lemma statements -/

/-- A registration is persistent. -/
instance reg_persistent' (tx : Loc) (B : BNs) (r : TxReg) :
    Persistent (reg (GF := GF) tx B r) := by
  unfold reg; infer_instance

private theorem isBoltCoreP_pkgInit (B : BNs) (N : Namespace) (db : Loc) (p : BFile) (sp : Loc)
    (t0 : Nat) :
    isBoltCoreP (GF := GF) B N db p sp t0 ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt := by
  unfold isBoltCoreP
  iintro ⟨-, -, -, H, -⟩
  iexact H

private theorem bytesPointsto_sub_acc (l : Loc) (dq : DFrac) (pg bs : List w8) (off : Nat)
    (hlen : off + bs.length ≤ pg.length) (hbs : bytesAt pg off bs.length = bs) :
    bytesPointsto (GF := GF) l dq pg ⊢ bytesPointsto (l +ₗ (off : Int)) dq bs ∗
      (bytesPointsto (l +ₗ (off : Int)) dq bs -∗ bytesPointsto l dq pg) := by
  have e : pg = pg.take off ++ (bs ++ (pg.drop off).drop bs.length) := by
    unfold bytesAt at hbs
    conv => lhs; rw [← List.take_append_drop off pg]
    conv => lhs; arg 2; rw [← List.take_append_drop bs.length (pg.drop off), hbs]
  have hk : (pg.take off).length = off := by simp; omega
  have Hs := (bytesPointsto_app (GF := GF) l dq (pg.take off) (bs ++ (pg.drop off).drop bs.length))
  have Hs2 := (bytesPointsto_app (GF := GF) (l +ₗ ((pg.take off).length : Int)) dq bs
    ((pg.drop off).drop bs.length))
  rw [← e, hk] at Hs
  rw [hk] at Hs2
  iintro Hp
  icases Hs.1 $$ Hp with ⟨H1, Hp⟩
  icases Hs2.1 $$ Hp with ⟨H2, H3⟩
  iframe H2
  iintro H2
  iapply Hs.2
  iframe H1
  iapply Hs2.2
  iframe


/-- **A page of the view, read** (U6 proves; every reader of a page uses it): its bytes at
the view's cells' fraction, and back. -/
theorem viewCells_page_acc (q : Qp) (v : View) (id : Nat) (pg : List w8)
    (h : v.pages !! id = some pg) :
    viewCells (GF := GF) q v ⊢ bytesPointsto (pageLoc v id) (DFrac.own q) pg ∗
      (bytesPointsto (pageLoc v id) (DFrac.own q) pg -∗ viewCells q v) := by
  unfold viewCells pageLoc
  exact (BigSepM.bigSepM_lookup_acc h).1

/-- **Bytes of the view at a location, read** (U6): any bytes `inViewLoc` places in a page of the
view (an inline page, a key), at some fraction, and back. -/
theorem viewCells_loc_acc (q : Qp) (v : View) (l : Loc) (bs : List w8) (h : inViewLoc v l bs) :
    viewCells (GF := GF) q v ⊢ ∃ dq : DFrac, bytesPointsto l dq bs ∗
      (bytesPointsto l dq bs -∗ viewCells q v) := by
  obtain ⟨id, pg, off, hpg, hlen, hbs, rfl⟩ := h
  have Ha := bytesPointsto_sub_acc (GF := GF) (v.base +ₗ ((id * 4096 : Nat) : Int)) (DFrac.own q)
    pg bs off hlen hbs
  rw [loc_add_assoc,
    show (((id * 4096 : Nat) : Int) + (off : Int)) = ((id * 4096 + off : Nat) : Int) by omega] at Ha
  iintro Hv
  unfold viewCells
  icases (BigSepM.bigSepM_lookup_acc hpg).1 $$ Hv with ⟨Hp, Hback⟩
  icases Ha $$ Hp with ⟨H2, Hpb⟩
  iexists DFrac.own q
  iframe H2
  iintro H2
  iapply Hback
  iapply Hpb
  iexact H2

/-- `n` shares `f` and one `r`. -/
def addNQ (f r : Qp) : Nat → Qp
  | 0 => r
  | n + 1 => f + addNQ f r n

theorem addNQ_val (f r : Qp) : ∀ n, (addNQ f r n).val = (n : Rat) * f.val + r.val
  | 0 => by simp only [addNQ]; push_cast; grind
  | n + 1 => by
    simp only [addNQ, Qp.val_add, addNQ_val f r n]
    push_cast; grind

omit hos [GooseSemantics] go_gctx sem in
private theorem viewCells_split_c (q1 q2 : Qp) (v : View) :
    viewCells (GF := GF) (q1 + q2) v ⊣⊢ viewCells q1 v ∗ viewCells q2 v := by
  unfold viewCells
  rw [← BigSepM.bigSepM_sep_eq]
  constructor
  · apply BigSepM.bigSepM_mono_of_forall
    intro k x
    exact ((bytesPointsto_dfractional (GF := GF) _ x).dfractional (DFrac.own q1) (DFrac.own q2)).1
  · apply BigSepM.bigSepM_mono_of_forall
    intro k x
    exact ((bytesPointsto_dfractional (GF := GF) _ x).dfractional (DFrac.own q1) (DFrac.own q2)).2

open Iris.ProofMode in
/-- A slice of the view at the cells' own fraction (the base positive). -/
private theorem viewCells_slice_acc_q (q : Qp) (v : View) (hb : 0 < v.base.addr) (s : GoSlice)
    (bs : List w8) (h : inViewAt v s bs) :
    viewCells (GF := GF) q v ⊢ s ↦*{DFrac.own q} bs ∗
      (s ↦*{DFrac.own q} bs -∗ viewCells q v) := by
  obtain ⟨hl, hlt, hsl, hsc⟩ := h
  have hpos : 0 < s.ptr.addr := by
    obtain ⟨id, pg, off, -, -, -, hp⟩ := hl
    rw [hp]; simp [Loc.add]; omega
  have hs' : s = slice.mk s.ptr (W64 (bs.length : Int)) (W64 (bs.length : Int)) := by
    cases s; simp only at hsl hsc ⊢; rw [hsl, hsc]
  have Ho := internal.common.bytesPointsto_ownSlice (GF := GF) s.ptr (DFrac.own q) bs hpos
    (by omega)
  rw [← hs'] at Ho
  obtain ⟨id, pg, off, hpg, hlen, hbs, hp⟩ := hl
  have Ha := bytesPointsto_sub_acc (GF := GF) (v.base +ₗ ((id * 4096 : Nat) : Int)) (DFrac.own q)
    pg bs off hlen hbs
  rw [loc_add_assoc,
    show (((id * 4096 : Nat) : Int) + (off : Int)) = ((id * 4096 + off : Nat) : Int) by omega,
    ← hp] at Ha
  iintro Hv
  unfold viewCells
  icases (BigSepM.bigSepM_lookup_acc hpg).1 $$ Hv with ⟨Hp, Hback⟩
  icases Ha $$ Hp with ⟨H2, Hpb⟩
  icases Ho.1 $$ H2 with H2
  iframe H2
  iintro H2
  iapply Hback
  iapply Hpb
  iapply Ho.2
  iexact H2

open Iris.ProofMode in
/-- The slices of `L` at a share `f` each, from `L.length` shares `f` and one more. -/
private theorem viewCells_slices_acc_n (v : View) (f r : Qp) (hb : 0 < v.base.addr) :
    ∀ (L : List (GoSlice × List w8)), (∀ x ∈ L, inViewAt v x.1 x.2) →
    viewCells (GF := GF) (addNQ f r L.length) v ⊢ ([∗list] x ∈ L, x.1 ↦*{DFrac.own f} x.2) ∗
      (([∗list] x ∈ L, x.1 ↦*{DFrac.own f} x.2) -∗ viewCells (addNQ f r L.length) v)
  | [], _ => by
    iintro Hv
    isplitr
    · iapply BigSepL.bigSepL_nil.2; iempintro
    · iintro -; iexact Hv
  | x :: L, h => by
    have hx := h x List.mem_cons_self
    have hL : ∀ y ∈ L, inViewAt v y.1 y.2 := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have IH := viewCells_slices_acc_n v f r hb L hL
    have hs := viewCells_split_c (GF := GF) f (addNQ f r L.length) v
    simp only [List.length_cons, addNQ]
    iintro Hv
    icases hs.1 $$ Hv with ⟨H1, H2⟩
    icases viewCells_slice_acc_q f v hb x.1 x.2 hx $$ H1 with ⟨Hb, Hb1⟩
    icases IH $$ H2 with ⟨HL, HL1⟩
    isplitl [Hb HL]
    · iapply BigSepL.bigSepL_cons.2
      iframe
    · iintro Hs
      icases BigSepL.bigSepL_cons.1 $$ Hs with ⟨Hx, Hs⟩
      iapply hs.2
      isplitl [Hx Hb1]
      · iapply Hb1; iexact Hx
      · iapply HL1; iexact Hs

/-- **Slices of the view, read together** (U6; `node.write`'s and `bytes.Compare`'s callers):
every slice of the list at one fraction, and back. -/
theorem viewCells_slices_acc (q : Qp) (v : View) (L : List (GoSlice × List w8))
    (hb : 0 < v.base.addr) (h : ∀ x ∈ L, inViewAt v x.1 x.2) :
    viewCells (GF := GF) q v ⊢ ∃ dq : DFrac, ([∗list] x ∈ L, x.1 ↦*{dq} x.2) ∗
      (([∗list] x ∈ L, x.1 ↦*{dq} x.2) -∗ viewCells q v) := by
  let f : Qp := q / (⟨((L.length : Rat) + 1), by
    have : (0 : Rat) ≤ L.length := by exact_mod_cast Nat.zero_le _
    grind⟩ : Qp)
  have hq : addNQ f f L.length = q := by
    rw [Qp.ext_iff, addNQ_val]
    simp only [f, Qp.val_div]
    have hn : ((L.length : Rat) + 1) ≠ 0 := by
      have : (0 : Rat) ≤ L.length := by exact_mod_cast Nat.zero_le _
      intro h; grind
    grind
  rw [← hq]
  iintro Hv
  iexists DFrac.own f
  iapply (viewCells_slices_acc_n (GF := GF) v f f hb L h) $$ Hv

-- `wtxHeap_node_acc` (false: a new record's parent could be itself): U8's `wtxHeap_setNode`
-- (`Rebalance/Heap.lean`); `wtxHeap_bkt_acc` (with the new record's `tx` field): U5's
-- `Txn/Heap.lean` (batch 11).

private instance isBoltP_persistent_c (B : BNs) (N : Namespace) (db : Loc) (p : BFile)
    (sp : Loc) (t0 : Nat) : Persistent (isBoltP (GF := GF) B N db p sp t0) := by
  unfold isBoltP; infer_instance

private instance BC_full_persistent_c (K : BC) : Persistent (K.full (GF := GF)) := by
  unfold BC.full isBoltP; infer_instance

private instance viewOf_persistent_c (r : TxReg) (v : View) :
    Persistent (viewOf (GF := GF) r v) := by
  unfold viewOf; infer_instance

private theorem QpMul_one_left_c (q : Qp) : QpMul 1 q = q :=
  Subtype.ext (by simp [QpMul])

open Iris.ProofMode in
/-- **A whole write transaction is its working state** (U5 proves; U7, U8, U9, U10 open their
`boltTx` with it): `wtxW` in mode `true`, its agreed state's half, the full database, the
committed data's quarter, and `wtxFrac`'s facts (batch 43/44: with `wrFacts`; maintainer 16: then `wrCurFacts`). -/
theorem boltTxDef_wtxW (B : BNs) (N : Namespace) (tx : Loc) (T : TxView) (hrw : T.rw = true) :
    boltTxDef (GF := GF) B N tx 1 T ⊣⊢
      ∃ (K : BC) (r : TxReg) (c : TxViewC) (X : WX),
        ⌜K.B = B ∧ K.N = N ∧ T = TxView.ofC c⌝ ∗ K.full ∗ viewOf r X.v ∗
        ghostVar r.n.v (1 : Qp).half (c, TxX.wr X) ∗ wtxW K tx r true X ∗
        ghostVar B.st (1 : Qp).half.half (T.base, X.v.txid) ∗
        ⌜wOK X ∧ T.cur = wtxData X ∧ T.base = X.v.data ∧ gensOK T X ∧ wrFacts X ∧
          wrCurFacts T X⌝ := by
  unfold boltTxDef
  simp only [hrw, ↓reduceIte]
  constructor
  · iintro ⟨%db, %p, %sp, %t0, %r, %c, %X, %Hc, #Hreg, #Hb, Hv, Hex, Hw⟩
    unfold wtxFrac viewW
    simp only [QpMul_one_left_c]
    icases Hw with ⟨Hh, Hf, Hvc, Hst, Hbk, Hnl, Hdb, ⟨%l, Hmf, %Hl⟩, Hln, ⟨#Hvf, #Hvo⟩, %Hfacts⟩
    iexists ⟨B, N, db, p, sp, t0⟩, r, c, X
    obtain ⟨hT, hdb, hrw'⟩ := Hc
    obtain ⟨h1, -, h3, h4, h5, h6, h7, h8, hma, h9, h10⟩ := Hfacts
    isplitr
    · ipureintro; exact ⟨rfl, rfl, hT⟩
    unfold BC.full
    iframe Hb Hv Hst Hvf
    isplitl [Hh Hf Hvc Hbk Hnl Hdb Hex Hmf Hln]
    · unfold wtxW wtxCore statsTok BC.core
      simp only [↓reduceIte]
      ihave #Hpk : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt $$ []
      · unfold isBoltP isBoltCoreP
        icases Hb with ⟨⟨-, -, -, $, -⟩, -⟩
      ihave #Hc : isBoltCoreP B N db p sp t0 $$ []
      · unfold isBoltP; icases Hb with ⟨$, -⟩
      iframe Hpk Hc Hreg Hh Hf Hbk Hnl Hvc Hvo Hex Hln
      iframe Hdb
      isplitr
      · ipureintro; exact ⟨hdb, hrw', h6, h7, h8, hma⟩
      iexists l; iframe Hmf; ipureintro; exact Hl
    ipureintro; exact ⟨h1, h3, h4, h5, h9, h10⟩
  · iintro ⟨%K, %r, %c, %X, %HK, #Hb, #Hvf, Hv, Hw, Hst, %Hfacts⟩
    obtain ⟨rfl, rfl, hT⟩ := HK
    unfold wtxW wtxCore statsTok
    simp only [↓reduceIte]
    icases Hw with ⟨⟨-, -, %Hr, #Hreg, Hh, Hf, Hbk, Hnl, Hdb, #Hvo, Hex, Hln⟩, Hvc, %l, Hmf, %Hl⟩
    iexists K.db, K.p, K.sp, K.t0, r, c, X
    isplitr
    · ipureintro; exact ⟨hT, Hr.1, Hr.2.1⟩
    unfold BC.full
    iframe Hreg Hb Hv Hex
    unfold wtxFrac
    simp only [QpMul_one_left_c]
    iframe Hh Hf Hvc Hst Hbk Hnl
    isplitl [Hdb]
    · iexact Hdb
    isplitl [Hmf]
    · iexists l; iframe Hmf; ipureintro; exact Hl
    iframe Hln
    isplitr
    · unfold viewW; iframe #
    ipureintro
    exact ⟨Hfacts.1, hrw, Hfacts.2.1, Hfacts.2.2.1, Hfacts.2.2.2.1, Hr.2.2.1, Hr.2.2.2.1,
      Hr.2.2.2.2.1, Hr.2.2.2.2.2, Hfacts.2.2.2.2.1, Hfacts.2.2.2.2.2⟩

open Iris.ProofMode in
/-- **A fraction of a write transaction is its working state at that fraction** (U6w; the
generalization of `boltTxDef_wtxW`, which is its case `q = 1` up to `wtxWQ_one`): `wtxWQ` at `q`
in mode `true`, its agreed state's share, the full database, the committed data's share, and
`wtxFrac`'s facts. -/
theorem boltTxDef_wtxWQ (B : BNs) (N : Namespace) (tx : Loc) (q : Qp) (T : TxView)
    (hrw : T.rw = true) :
    boltTxDef (GF := GF) B N tx q T ⊣⊢
      ∃ (K : BC) (r : TxReg) (c : TxViewC) (X : WX),
        ⌜K.B = B ∧ K.N = N ∧ T = TxView.ofC c⌝ ∗ K.full ∗ viewOf r X.v ∗
        ghostVar r.n.v q.half (c, TxX.wr X) ∗ wtxWQ K tx r true q X ∗
        ghostVar B.st (QpMul q (1 : Qp).half.half) (T.base, X.v.txid) ∗
        ⌜wOK X ∧ T.cur = wtxData X ∧ T.base = X.v.data ∧ gensOK T X ∧ wrFacts X ∧
          wrCurFacts T X⌝ := by
  unfold boltTxDef
  simp only [hrw, ↓reduceIte]
  constructor
  · iintro ⟨%db, %p, %sp, %t0, %r, %c, %X, %Hc, #Hreg, #Hb, Hv, Hex, Hw⟩
    unfold wtxFrac viewW
    icases Hw with ⟨Hh, Hf, Hvc, Hst, Hbk, Hnl, Hdb, ⟨%l, Hmf, %Hl⟩, Hln, ⟨#Hvf, #Hvo⟩, %Hfacts⟩
    iexists ⟨B, N, db, p, sp, t0⟩, r, c, X
    obtain ⟨hT, hdb, hrw'⟩ := Hc
    obtain ⟨h1, -, h3, h4, h5, h6, h7, h8, hma, h9, h10⟩ := Hfacts
    isplitr
    · ipureintro; exact ⟨rfl, rfl, hT⟩
    unfold BC.full
    iframe Hb Hv Hst Hvf
    isplitl [Hh Hf Hvc Hbk Hnl Hdb Hex Hmf Hln]
    · unfold wtxWQ wtxCoreQ statsTok BC.core
      simp only [↓reduceIte]
      ihave #Hpk : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt $$ []
      · unfold isBoltP isBoltCoreP
        icases Hb with ⟨⟨-, -, -, $, -⟩, -⟩
      ihave #Hc : isBoltCoreP B N db p sp t0 $$ []
      · unfold isBoltP; icases Hb with ⟨$, -⟩
      iframe Hpk Hc Hreg Hh Hf Hbk Hnl Hvc Hvo Hex Hln
      iframe Hdb
      isplitr
      · ipureintro; exact ⟨hdb, hrw', h6, h7, h8, hma⟩
      iexists l; iframe Hmf; ipureintro; exact Hl
    ipureintro; exact ⟨h1, h3, h4, h5, h9, h10⟩
  · iintro ⟨%K, %r, %c, %X, %HK, #Hb, #Hvf, Hv, Hw, Hst, %Hfacts⟩
    obtain ⟨rfl, rfl, hT⟩ := HK
    unfold wtxWQ wtxCoreQ statsTok
    simp only [↓reduceIte]
    icases Hw with ⟨⟨-, -, %Hr, #Hreg, Hh, Hf, Hbk, Hnl, Hdb, #Hvo, Hex, Hln⟩, Hvc, %l, Hmf, %Hl⟩
    iexists K.db, K.p, K.sp, K.t0, r, c, X
    isplitr
    · ipureintro; exact ⟨hT, Hr.1, Hr.2.1⟩
    unfold BC.full
    iframe Hreg Hb Hv Hex
    unfold wtxFrac
    iframe Hh Hf Hvc Hst Hbk Hnl
    isplitl [Hdb]
    · iexact Hdb
    isplitl [Hmf]
    · iexists l; iframe Hmf; ipureintro; exact Hl
    iframe Hln
    isplitr
    · unfold viewW; iframe #
    ipureintro
    exact ⟨Hfacts.1, hrw, Hfacts.2.1, Hfacts.2.2.1, Hfacts.2.2.2.1, Hr.2.2.1, Hr.2.2.2.1,
      Hr.2.2.2.2.1, Hr.2.2.2.2.2, Hfacts.2.2.2.2.1, Hfacts.2.2.2.2.2⟩

/-- **A reader is a reader with its view** (U6 proves; the read path's internal reader specs are
over `rdTxK`). -/
theorem rdTx_rdTxK (B : BNs) (N : Namespace) (tx : Loc) (src : PairSrc) (q : Qp) (T : TxView) :
    rdTx (GF := GF) B N tx src q T ⊣⊢
      ∃ (K : BC) (v : View), ⌜K.B = B ∧ K.N = N⌝ ∗ rdTxK K tx src q T v := by
  constructor
  · unfold rdTx
    iintro ⟨%db, %p, %sp, %t0, %r, %c, %v, %mv, %k, %Hc, #Hreg, #Hcore, Hv, Hex, Hrt, Hpool⟩
    iexists ⟨B, N, db, p, sp, t0⟩, v
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    unfold rdTxK BC.core
    iexists r, c, mv, k
    obtain ⟨h1, h2, h3, h4⟩ := Hc
    isplitr
    · ipureintro; exact ⟨h1, h2, h3, h4⟩
    ihave #Hpk := isBoltCoreP_pkgInit B N db p sp t0 $$ Hcore
    simp only
    iframe; iframe #
  · unfold rdTx rdTxK BC.core
    iintro ⟨%K, %v, %HK, %r, %c, %mv, %k, %Hc, #Hreg, -, #Hcore, Hv, Hex, Hrt, Hpool⟩
    obtain ⟨rfl, rfl⟩ := HK
    iexists K.db, K.p, K.sp, K.t0, r, c, v, mv, k
    isplitr
    · ipureintro; exact Hc
    iframe; iframe #

/-- **A reader's root bucket** (U6): `tx.root` at the reader's fraction, as `rBkt` of the view's
root, and back. -/
theorem rdTxK_root (K : BC) (tx : Loc) (src : PairSrc) (q : Qp) (T : TxView) (v : View) :
    rdTxK (GF := GF) K tx src q T v ⊢ rBkt v tx (txRoot (GF := GF) tx) (DFrac.own q) (rootVal v) ∗
      (rBkt v tx (txRoot (GF := GF) tx) (DFrac.own q) (rootVal v) -∗ rdTxK K tx src q T v) := by
  unfold rdTxK rtxFrac
  iintro ⟨%r, %c, %mv, %k, %Hc, Hreg, Hpk, Hcore, Hv, Hex,
    ⟨%t, Hw, Hm, Hme, Hrb, Hfp, Hpg, Hch, Hwf, Hdb, Hmv, Hvc, Hmap, Hvo, Hrdx, %Hf⟩, Hpool⟩
  isplitl [Hrb]
  · iexact Hrb
  iintro Hrb
  iexists r, c, mv, k
  isplitr
  · ipureintro; exact Hc
  iframe
  ipureintro; exact Hf

/-- A reader's view: `T` is its snapshot, of a `treeOK` committed state (U6). -/
theorem rdTxK_view (K : BC) (tx : Loc) (src : PairSrc) (q : Qp) (T : TxView) (v : View) :
    rdTxK (GF := GF) K tx src q T v ⊢ ⌜T = TxView.ro v.data ∧ viewWF v⌝ := by
  unfold rdTxK rtxFrac
  iintro ⟨%r, %c, %mv, %k, -, -, -, -, -, -, ⟨%t, -, -, -, -, -, -, -, -, -, -, -, -, -, -, %Hf⟩, -⟩
  ipureintro; exact ⟨Hf.1, Hf.2.1⟩

end ctx

end bbolt
end EtcdGrove
end Perennial
