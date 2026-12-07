/-
Lean-first (no Rocq counterpart).

# lintest: the specs' vocabulary and the proof's ghost log (2026-10-14)

## The closures

- `clockSpec clockVal Eclk f`: the clock `f` (a `Clock`) is logically atomic (TaDa,
  Perennial's `<<{ … }>>` notation, `ProgramLogic/AtomicFupd.lean`) over its abstract value
  `clockVal t`, with its own invariants in `Eclk`, and monotone: a reading returns the new
  value `t'`, and `t ≤ t'` (signed: the clock is an `int64`).
- `applySpec S inOk libState Eapp f`: the library `f` is logically atomic against
  porcupine's sequential model `S.M` over the library's abstract state `libState s`: given an
  input `i` with `inOk i`, at its linearization point it takes the state from `s` to `s'`
  with the output `o`, and `S.M.step s (i, o) = some s'`; it returns an output `o'` the model
  cannot tell apart from `o` (`S.M.step s (i, o') = S.M.step s (i, o)` for every `s`: `o' = o`
  for most libraries; one whose answer holds a value made after the linearization point, a
  store's error, returns that), with what porcupine's `Step` needs of the input and the returned
  output (`S.ioOk i o'`). (Until 2026-11-19 it returned the committed `o` itself, which the k8s
  driver's `Apply` cannot meet: its answer holds the store's error, allocated after the store's
  read.) It is lent the calling
  goroutine's thread token (`threadTok`), which it gives back: every call is made by one of
  `Run`'s clients, a goroutine of its own, and a library may need the token for a resource
  bounded by the live threads (an `RWMutex`'s reader slot: Perennial lends them against thread
  tokens, `Perennial/Proof/sync/RWMutexThreads.lean`). (Until 2026-10-28 it was given nothing,
  which no library that read-locks an `RWMutex` can meet: `notes/logkv-eval-rw.md`.)
- `genSpec f inOk`: the input generator, called with a client's index (`0 ≤ id`: `Run` calls it
  with `0, ..., clients - 1`), returns a value `i` with `inOk i`, persistently. (Until
  2026-10-28 it was required of every `id`, negative ones included, which a generator indexing a
  table by `id % n`, logkv's `vals[id%4]`, does not meet: it panics on a negative `id`.)
  `inOk` is the library's notion of a well-formed input (e.g. `∃ b, i = boxed bool b` for a
  library that asserts `input.(bool)`); `True` covers any input. Within it, the result holds
  for whatever inputs `gen` picks, e.g. at random.

All three are persistent: every client calls them concurrently.

## The ghost log

`Run`'s invariant (`linInv`, at `lintestN`) holds the library's state `libState s`, the clock's
value `clockVal t`, and the log `L` of the operations linearized so far, in their order, each
with the clock's value at its linearization point (`LinRec`, `LinTheory.lean`). Each client
`c` owns the fragment `c ↪[γ] (Lc, lr)` of a ghost map whose authority is in the invariant:
its records `Lc` (the `io` and `τ` of its linearized operations, in order) and the last value
`lr` it read from the clock. `InvOk` relates them: the log's entries of client `c` are its
records (`filt`), every `τ` and every `lr` is at most the clock's current value, `τ` is sorted
along the log, and the model runs the log to `s`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.LinTheory
public import Perennial.ProgramLogic.AtomicFupd
public import Perennial.Ghost.SavedProp

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace lintest

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

/-- The invariant's namespace. -/
abbrev lintestN : Namespace := nroot.@"lintest"

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable {σ : Type}

/-- A monotone, logically atomic clock (see the file header). -/
def clockSpec (clockVal : w64 → IProp GF) (Eclk : CoPset) (f : GoFunc) : IProp GF :=
  iprop(<<{ ∀∀ t, clockVal t }>> (App (Val #f) (Val #())) @@ Eclk
    <<{ ∃∃ t', clockVal t' ∗ ⌜sint.Z t ≤ sint.Z t'⌝ }>> {{ RET #t'; True }})

/-- A library operation, logically atomic against the model, lent the calling goroutine's
thread token (see the file header). -/
def applySpec (S : ModelSpec GF σ) (inOk : GoInterface → IProp GF) (libState : σ → IProp GF)
    (Eapp : CoPset) (f : GoFunc) : IProp GF :=
  iprop(∀ i : GoInterface,
    {{ inOk i ∗ threadTok }} <<{ ∀∀ s, libState s }>> (App (Val #f) (Val #i)) @@ Eapp
    <<{ ∃∃ s' o, libState s' ∗ ⌜S.M.step s (i, o) = some s'⌝ }>>
    {{ (o' : GoInterface), RET #o'; ⌜∀ s, S.M.step s (i, o') = S.M.step s (i, o)⌝ ∗
        S.ioOk i o' ∗ threadTok }})

/-- The input generator (see the file header). -/
def genSpec (f : GoFunc) (inOk : GoInterface → IProp GF) : IProp GF :=
  iprop(∀ id : w64,
    {{ ⌜0 ≤ sint.Z id⌝ }} (App (Val #f) (Val #id)) {{ (i : GoInterface), RET #i; □ inOk i }})

/-- `genSpec` with the clients' count `n` (K8-36, B1): `gen` is called only with `0 ≤ id < n` (as in Go:
`RunLin2` spawns `runClient(id, …)` for `id < clients + clients2`), for a generator that indexes a table of
the clients by `id` (k8s dist's `addrs[in.Client]`). `genSpec` implies it (`genSpec_genSpecB`). -/
def genSpecB (f : GoFunc) (inOk : GoInterface → IProp GF) (n : Int) : IProp GF :=
  iprop(∀ id : w64,
    {{ ⌜0 ≤ sint.Z id ∧ sint.Z id < n⌝ }} (App (Val #f) (Val #id)) {{ (i : GoInterface), RET #i; □ inOk i }})

instance clockSpec_persistent (clockVal : w64 → IProp GF) (Eclk : CoPset) (f : GoFunc) :
    Persistent (clockSpec clockVal Eclk f) := by unfold clockSpec; infer_instance
instance applySpec_persistent (S : ModelSpec GF σ) (inOk : GoInterface → IProp GF)
    (libState : σ → IProp GF) (Eapp : CoPset) (f : GoFunc) :
    Persistent (applySpec S inOk libState Eapp f) := by
  unfold applySpec; infer_instance
instance genSpec_persistent (f : GoFunc) (inOk : GoInterface → IProp GF) :
    Persistent (genSpec f inOk) := by
  unfold genSpec; infer_instance
instance genSpecB_persistent (f : GoFunc) (inOk : GoInterface → IProp GF) (n : Int) :
    Persistent (genSpecB f inOk n) := by
  unfold genSpecB; infer_instance

theorem genSpec_genSpecB (f : GoFunc) (inOk : GoInterface → IProp GF) (n : Int) :
    genSpec f inOk ⊢ genSpecB f inOk n := by
  iintro #Hg
  iunfold genSpecB
  iintro %id %Φ !> %Hid HΦ
  iunfold genSpec at Hg
  iapply Hg
  · ipureintro; exact Hid.1
  · iexact HΦ

theorem genSpecB_mono (f : GoFunc) (inOk : GoInterface → IProp GF) (n m : Int) (h : m ≤ n) :
    genSpecB f inOk n ⊢ genSpecB f inOk m := by
  iintro #Hg
  iunfold genSpecB
  iintro %id %Φ !> %Hid HΦ
  iunfold genSpecB at Hg
  iapply Hg
  · ipureintro; exact ⟨Hid.1, by omega⟩
  · iexact HΦ

/-! ## The model family (D1, kv scw, 2026-12-06)

An operation's values may hold pointers (txnwork's `Input`/`Output` hold slices), so porcupine's
pure model can read them only through a table of the operations' decodings, chosen once the run is
over (as k8s's `realMS L`, at check time): `LinFam`. The library is linearized against a model `M`
on decoded operations `D`: at its linearization point it commits a decoding `d` (the output's
pointers may not exist yet), and returns an output `o` with `dOk i o d` (persistent: e.g. `i` and
`o` hold `d`, read-only). The checker's model is the family `S L` over tables `L : T`; `tab`: the
decodings of any operations, each with its `dOk`, fit one table `L`, at which `S L` steps each
operation as `M` steps its decoding and has its `ioOk`. `init`: every `S L` starts where `M` does.
A run with one model `S` is the constant family `LinFam.const S` (`D := OpV`, one table). -/

/-- **A model family** (see above). -/
structure LinFam (GF : BundledGFunctors) (σ : Type) where
  D : Type
  D_countable : Pos.Countable D
  M : SeqModel σ D
  dOk : GoInterface → GoInterface → D → IProp GF
  dOk_pers : ∀ i o d, Persistent (dOk i o d)
  T : Type
  S : T → ModelSpec GF σ
  init : ∀ L, (S L).M.init = M.init
  tab : ∀ ds : List (OpV × D), ([∗list] e ∈ ds, dOk e.1.1 e.1.2 e.2) ⊢
    ∃ L : T, ⌜∀ e ∈ ds, ∀ s, (S L).M.step s e.1 = M.step s e.2⌝ ∗
      [∗list] e ∈ ds, (S L).ioOk e.1.1 e.1.2
  /-- **The model's states, ordered** (`le s t`: every decoding `s` allows, `t` allows, to a larger
  state; `mono`): a library commits a state `s'` before its answer exists (`decApplySpec`), and the
  answer, once chosen, steps the model to a state at least `s'`. By default equality (a model whose
  next state the operation's input fixes). A model of sets of configurations (txnwork's `tSeq`, whose
  next state keeps the configurations the answer is valid at) orders them by inclusion. -/
  le : σ → σ → Prop := Eq
  le_refl : ∀ s, le s s := by intro s; rfl
  le_trans : ∀ a b c, le a b → le b c → le a c := by
    intro a b c h1 h2; exact h1.trans h2
  mono : ∀ s t d u, le s t → M.step s d = some u → ∃ u', M.step t d = some u' ∧ le u u' := by
    intro s t d u h hs; subst h; exact ⟨u, hs, rfl⟩

instance LinFam.countable (F : LinFam GF σ) : Pos.Countable F.D := F.D_countable

instance LinFam.dOk_persistent (F : LinFam GF σ) (i o : GoInterface) (d : F.D) :
    Persistent (F.dOk i o d) := F.dOk_pers i o d

/-- The decodings' `dOk` facts. -/
def decsOk (F : LinFam GF σ) (ds : List (OpV × F.D)) : IProp GF :=
  iprop([∗list] e ∈ ds, F.dOk e.1.1 e.1.2 e.2)

instance decsOk_persistent (F : LinFam GF σ) (ds : List (OpV × F.D)) :
    Persistent (decsOk F ds) := by
  unfold decsOk; infer_instance

/-- The model on operations with their decodings: it steps as `M` steps the decoding. -/
def liftM {D : Type} (M : SeqModel σ D) : SeqModel σ (OpV × D) where
  init := M.init
  step s x := M.step s x.2

/-- The decodings `d` valid for a commit from `p.1` to `p.2` (`decApplySpec`'s return: `d` steps the
model from `p.1` to a state at least `p.2`). -/
def validFor (F : LinFam GF σ) (p : σ × σ) (d : F.D) : Prop :=
  ∃ u, F.M.step p.1 d = some u ∧ F.le p.2 u

/-- **The model on `runClient`'s records** (`decApplySpec`): a record is an operation with its decoding
(`.inl d`, stepped as `F.M` steps `d`), or, between the operation's commit and its return, a key `k`
(`.inr k`) of the states `P k = (s, s')` it committed from and to, which steps any state at least `s`
to `s'`. The log runs to a state at least the library's (`linInvP`): a record's decoding, swapped in at
return, steps to a state at least `s'` (`validFor`, `F.mono`). (The states are kept in `P`, a function
the invariant holds, and not in the record: a client's records are ghost state, whose values must be
countable.) -/
def liftP (F : LinFam GF σ) (P : Nat → σ × σ) : SeqModel σ (OpV × (F.D ⊕ Nat)) where
  init := F.M.init
  step s x := match x.2 with
    | .inl d => F.M.step s d
    | .inr k => by classical exact if F.le (P k).1 s then some (P k).2 else none

/-- A record with its decoding, as `runClient`'s ghost log keeps it (`liftP`). -/
def inlRec {D : Type} (q : (OpV × D) × w64) : (OpV × (D ⊕ Nat)) × w64 :=
  ((q.1.1, .inl q.1.2), q.2)

/-- A library operation, logically atomic against the family's model on decodings, lent the calling
goroutine's thread token: at its linearization point it takes the state from `s` to `s'`, before its
answer exists; it returns an output `o` and a decoding `d` with `F.dOk i o d` that the model steps
from `s` (the state it committed at) to a state at least `s'` (`F.le`: at the default, exactly `s'`).
An answer chosen after the commit: a range's reply, whose order of a sort's ties etcd fixes after
the read (`txn.srvRangeOk`), is valid at the committed state only. (Until 2026-12-06 it committed the
decoding itself, `decApplySpecC`, which gives it: `decApplySpecC_A`.) -/
def decApplySpec (F : LinFam GF σ) (inOk : GoInterface → IProp GF) (libState : σ → IProp GF)
    (Eapp : CoPset) (f : GoFunc) : IProp GF :=
  iprop(∀ i : GoInterface,
    {{ inOk i ∗ threadTok }} <<{ ∀∀ s, libState s }>> (App (Val #f) (Val #i)) @@ Eapp
    <<{ ∃∃ s', libState s' }>>
    {{ (o : GoInterface) (d : F.D), RET #o;
        F.dOk i o d ∗ ⌜∃ u, F.M.step s d = some u ∧ F.le s' u⌝ ∗ threadTok }})

instance decApplySpec_persistent (F : LinFam GF σ) (inOk : GoInterface → IProp GF)
    (libState : σ → IProp GF) (Eapp : CoPset) (f : GoFunc) :
    Persistent (decApplySpec F inOk libState Eapp f) := by
  unfold decApplySpec; infer_instance

/-- **`decApplySpec`'s form committing the decoding** (its form until 2026-12-06): at its
linearization point it commits a decoding `d` the model steps, and it returns an output `o` with
`F.dOk i o d`. Kept for the libraries whose answer exists at their linearization point, which prove
this form and get `decApplySpec` from it (`decApplySpecC_A`): every `applySpec` library, through
`applySpec_constC` (lintest's `counter`, `logkv*`, KvRaft's `kvcheck`, RaftWitness's `kvwitness`,
k8s's `etcd3` and `dist`), and, in its client-indexed form (`perclient`'s `decApplySpecId`), remote's
node 0, from `Do`'s prophecy of the reply's bytes. -/
def decApplySpecC (F : LinFam GF σ) (inOk : GoInterface → IProp GF) (libState : σ → IProp GF)
    (Eapp : CoPset) (f : GoFunc) : IProp GF :=
  iprop(∀ i : GoInterface,
    {{ inOk i ∗ threadTok }} <<{ ∀∀ s, libState s }>> (App (Val #f) (Val #i)) @@ Eapp
    <<{ ∃∃ s' d, libState s' ∗ ⌜F.M.step s d = some s'⌝ }>>
    {{ (o : GoInterface), RET #o; F.dOk i o d ∗ threadTok }})

instance decApplySpecC_persistent (F : LinFam GF σ) (inOk : GoInterface → IProp GF)
    (libState : σ → IProp GF) (Eapp : CoPset) (f : GoFunc) :
    Persistent (decApplySpecC F inOk libState Eapp f) := by
  unfold decApplySpecC; infer_instance

/-- Committing the decoding gives `decApplySpec` (the answer, chosen at the commit, steps to `s'`). -/
theorem decApplySpecC_A (F : LinFam GF σ) (inOk : GoInterface → IProp GF)
    (libState : σ → IProp GF) (Eapp : CoPset) (f : GoFunc) :
    decApplySpecC F inOk libState Eapp f ⊢ decApplySpec F inOk libState Eapp f := by
  iintro #Ha
  unfold decApplySpec
  iintro %i !> %Φ Hpre HAU
  iunfold decApplySpecC at Ha
  iapply Ha $$ %i Hpre
  inext
  imod HAU with ⟨%s, Hlib, Hk⟩
  imodintro
  iexists s
  iframe Hlib
  iintro %s' %d ⟨Hlib, %Hstep⟩
  imod Hk $$ %s' Hlib with Hk
  imodintro
  iintro %o ⟨Hd, Htt⟩
  iapply Hk $$ %o %d
  iframe Hd Htt
  ipureintro
  exact ⟨s', Hstep, F.le_refl s'⟩

theorem const_tab (S : ModelSpec GF σ) : ∀ ds : List (OpV × OpV),
    ([∗list] e ∈ ds, iprop(⌜∀ s, S.M.step s (e.1.1, e.1.2) = S.M.step s e.2⌝ ∗
      S.ioOk e.1.1 e.1.2)) ⊢
    ⌜∀ e ∈ ds, ∀ s, S.M.step s e.1 = S.M.step s e.2⌝ ∗ [∗list] e ∈ ds, S.ioOk e.1.1 e.1.2
  | [] => by
    iintro -
    isplitr
    · ipureintro; intro e he; cases he
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
  | e :: ds => by
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨%h1, Hio⟩, H⟩
    icases const_tab S ds $$ H with ⟨%h2, H⟩
    isplitr
    · ipureintro
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h1
      · exact h2 x hx
    · iapply BigSepL.bigSepL_cons.2
      iframe

/-- **The constant family**: one model `S`, decoding each operation as itself; `dOk i o d`: the
model cannot tell `(i, o)` from `d`, and `S.ioOk i o`. -/
abbrev LinFam.const (S : ModelSpec GF σ) : LinFam GF σ where
  D := OpV
  D_countable := inferInstance
  M := S.M
  dOk i o d := iprop(⌜∀ s, S.M.step s (i, o) = S.M.step s d⌝ ∗ S.ioOk i o)
  dOk_pers _ _ _ := by infer_instance
  T := Unit
  S _ := S
  init _ := rfl
  tab ds := by
    iintro H
    iexists ()
    iapply const_tab S ds
    iexact H

/-- `applySpec S` is `decApplySpecC` at the constant family. -/
theorem applySpec_constC (S : ModelSpec GF σ) (inOk : GoInterface → IProp GF)
    (libState : σ → IProp GF) (Eapp : CoPset) (f : GoFunc) :
    applySpec S inOk libState Eapp f ⊢ decApplySpecC (LinFam.const S) inOk libState Eapp f := by
  iintro #Ha
  unfold decApplySpecC
  iintro %i !> %Φ Hpre HAU
  iunfold applySpec at Ha
  iapply Ha $$ %i Hpre
  inext
  imod HAU with ⟨%s, Hlib, Hk⟩
  imodintro
  iexists s
  iframe Hlib
  iintro %s' %o ⟨Hlib, %Hstep⟩
  imod Hk $$ %s' %(i, o) [Hlib] with Hk
  · iframe; ipureintro; exact Hstep
  imodintro
  iintro %o' ⟨%Heq, Hio, Htt⟩
  iapply Hk
  iframe Htt
  dsimp only [LinFam.const]
  iframe Hio
  ipureintro
  exact Heq

/-- `applySpec S` is `decApplySpec` at the constant family (statement unchanged). -/
theorem applySpec_const (S : ModelSpec GF σ) (inOk : GoInterface → IProp GF)
    (libState : σ → IProp GF) (Eapp : CoPset) (f : GoFunc) :
    applySpec S inOk libState Eapp f ⊢ decApplySpec (LinFam.const S) inOk libState Eapp f :=
  (applySpec_constC S inOk libState Eapp f).trans (decApplySpecC_A _ _ _ _ _)

end defs

section defsLC
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable {σ : Type}

/-- `isModel S m` is the constant family's. -/
theorem isModel_const (S : ModelSpec GF σ) (m : Model) :
    isModel S m ⊢ □ ∀ L : (LinFam.const S).T, isModel ((LinFam.const S).S L) m := by
  iintro #H
  imodintro
  iintro %L
  dsimp only [LinFam.const]
  iexact H

end defsLC

/-! ## The ghost log -/

section ghost
variable [GooseExts]

/-- A client's ghost value: its records (an operation's value `α`: its input and output with their
decoding, `OpV × F.D`; and the clock's value at its linearization point) and the last value it read
from the clock. -/
abbrev ClientV (α : Type) := List (α × w64) × w64

/-- Client `c`'s records as log entries. -/
def toRecs {α : Type} (c : Nat) (Lc : List (α × w64)) : List (LinRec α) :=
  clientRecs c (Lc.map fun p => (p.1, sint.Z p.2))

/-- Client `c`'s records in the ghost map (none if `c` is not there). -/
def recsOf {α : Type} (Ls : GMap Nat (ClientV α)) (c : Nat) : List (α × w64) :=
  ((Ls.lookup c).map Prod.fst).getD []

/-- What the invariant knows of the library's state `s`, the clock's value `t`, the log `L`
and the clients' ghost values `Ls`, for `n` clients (see the file header). -/
structure InvOk {σ α : Type} (M : SeqModel σ α) (n : Nat) (s : σ) (t : w64)
    (L : List (LinRec α)) (Ls : GMap Nat (ClientV α)) : Prop where
  runs : run M M.init (L.map LinRec.io) = some s
  sorted : L.Pairwise fun a b => a.τ ≤ b.τ
  le_t : ∀ e ∈ L, e.τ ≤ sint.Z t
  lr_le : ∀ c v, Ls.lookup c = some v → sint.Z v.2 ≤ sint.Z t
  dom : ∀ c v, Ls.lookup c = some v → c < n
  filt : ∀ c, L.filter (fun e => e.c == c) = toRecs c (recsOf Ls c)

/-- Client `id`'s trace `hc` matches its records `Lc`: one operation per record, of client
`id`, with the record's input and output, called before the record's linearization point and
returned after it. -/
def ClientOk (id : w64) (hc : List Operation) (Lc : List (OpV × w64)) : Prop :=
  hc.length = Lc.length ∧ ∀ (j : Nat) (o : Operation) (p : OpV × w64),
    hc[j]? = some o → Lc[j]? = some p →
    o.ClientId' = id ∧ (o.Input', o.Output') = p.1 ∧ sint.Z o.Call' ≤ sint.Z p.2 ∧
      sint.Z p.2 ≤ sint.Z o.Return'

/-- A record without its decoding. -/
def prjRec {D : Type} (q : (OpV × D) × w64) : OpV × w64 := (q.1.1, q.2)

end ghost

section inv
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable {σ α : Type} [Pos.Countable α]

/-- `Run`'s invariant (see the file header). -/
abbrev linInv (M : SeqModel σ α) (libState : σ → IProp GF) (clockVal : w64 → IProp GF)
    (n : Nat) (γ : GName) : IProp GF :=
  iprop(∃ (s : σ) (t : w64) (L : List (LinRec α)) (Ls : GMap Nat (ClientV α)),
    libState s ∗ clockVal t ∗ ghostMapAuth γ 1 Ls ∗ ⌜InvOk M n s t L Ls⌝)

/-- Client `c`'s ghost value. -/
abbrev clientTok (γ : GName) (c : Nat) (v : ClientV α) : IProp GF :=
  ghostMapElem γ c (DFrac.own 1) v

/-- A log record of `runClient`'s (`liftP`), between its commit and its return (`.inr k`): the saved
predicate `k` holds the decodings valid for its commit, `P k` (`validFor`), for the client to show, at
return, that its decoding is one of them. -/
def pendRec (F : LinFam GF σ) (P : Nat → σ × σ) (e : LinRec (OpV × (F.D ⊕ Nat))) : IProp GF :=
  match e.io.2 with
  | .inl _ => iprop(True)
  | .inr k => savedPredOwn k DFrac.discard (fun d : F.D => iprop(⌜validFor F (P k) d⌝))

instance pendRec_persistent (F : LinFam GF σ) (P : Nat → σ × σ) (e : LinRec (OpV × (F.D ⊕ Nat))) :
    Persistent (pendRec F P e) := by
  unfold pendRec; split <;> infer_instance

/-- **`runClient`'s invariant** (`linInv` for a library that commits before its answer exists,
`decApplySpec`): the library's state `s`, the log `L`, which runs at `liftP F P` to a state `u` at
least `s`, its pending records' saved predicates (`pendRec`), the clock and the clients' ghost
values. -/
def linInvP (F : LinFam GF σ) (libState : σ → IProp GF) (clockVal : w64 → IProp GF) (n : Nat)
    (γ : GName) : IProp GF :=
  iprop(∃ (P : Nat → σ × σ) (s u : σ) (t : w64) (L : List (LinRec (OpV × (F.D ⊕ Nat))))
      (Ls : GMap Nat (ClientV (OpV × (F.D ⊕ Nat)))),
    libState s ∗ clockVal t ∗ ghostMapAuth γ 1 Ls ∗ ⌜F.le s u ∧ InvOk (liftP F P) n u t L Ls⌝ ∗
    □ [∗list] e ∈ L, pendRec F P e)

end inv

end lintest
end EtcdGrove
end Perennial
