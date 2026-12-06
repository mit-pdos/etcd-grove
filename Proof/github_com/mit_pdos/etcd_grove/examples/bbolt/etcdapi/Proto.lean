/-
Lean-first (no Rocq counterpart).

# etcdapi: the address protocol (2026-12-05, W2 of `notes/bbolt-etcdapi-proof.md`, §D)

What crosses a connection to the server's address `d.Server`: one **conversation** per connection,
the checker's requests and the server's answers alternating, each a frame (`WireDefs.lean`).

**The conversation's names** (`ConvNames`, the slot's key): the operation's token `tok`; `reqs`, the
requests written (a monotone list, the checker's authority: `convC`); `anss`, the answers written (a
monotone list, the server's authority, handed over in the slot's deposit); `base`, the state a session's
transaction started from (a one-element monotone list the server sets at its `Begin`: `baseIs`).

**The hand-off** is a deposit slot of the net library (`GooseLang/Ext/Net/Slot.lean`), keyed by the
conversation's names: after `dial`, the checker registers the connection (`depSlot_register`, with its
`connFresh cn false`) and deposits `convDeposit k` (both events' tokens `lpR`/`lpC`, the answers'
authority, the base's); the server, once it has read a whole first frame (`convReady`), claims it
(`depSlot_claim`) and serves the conversation. A slot is per connection, so a server generation that
claimed and crashed took the deposit with it: the conversation's outcome is unknown. The slot's
outcome is not used (`Unit`, `True`): the answers come over the wire.

**The protocols** (`reqP`, what the checker writes; `ansP`, what the server writes; `etcdapiAddr a`,
both at the address): the bytes written are the frames of the conversation's requests (`reqsOk`: one
transaction, view, shared view or defragmentation; or a session, `Begin` then operations then the end;
every operation `opOk`; a commit request needs `askedCommit`), and of its answers (each `ansOk`, the
row of its request in the note's §D table):

| request | answer | `ansOk` |
|---|---|---|
| `txn w c ops`, `view ops`, `shared ops` | `Ans.txn code rs` | if a success (`code = cOK`, a result per operation, none `cErr`): `knownEv tok t rs` |
| `begin w` | `Ans.code c` | if `cOK`: the base `B`, read by a durable read event of `tok` |
| `op o` | `Ans.res r` | if `r.code ≠ cErr`: `r` is `o`'s result in the session's operations run from `B` |
| `fin c` | `Ans.code code` | if `c`, the session writable and `code = cOK`: a durable commit of the session from `B` |
| `defrag l` | `Ans.code _` | nothing |

An answer of the wrong shape for its request is `False`: the server never writes one.

**The checker's end** (`convC c k rs ans`): the connection `c` registered with `k`, its requests `rs`
written and as many answers `ans` read (each with its `ansOk`), the read deadline's token; once a send
or a receive fails, `convDead c` (enough to close it).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Ghost
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireBuf
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.GenDefs
public import GooseLang.Ext.Net.Slot

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProofMode Net
open bbolt (Data BktData BoltEnt bktEnts)

/-! ## The pure protocol -/

section pure
variable [GooseExts]

/-- Go's `etcdapi.Deployment`. -/
abbrev EDeployment := github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Deployment

/-- How a transaction runs (`Txn.How`: `howOneShot`, ..., `howDefrag`, `iota` from 0). -/
def hwOneShot : w8 := W8 0
def hwView : w8 := W8 1
def hwShared : w8 := W8 2
def hwSession : w8 := W8 3
def hwDefrag : w8 := W8 4

/-- A transaction `oneShot` runs, by `how`: a one-shot transaction (`reqTxn`), or a view or shared
view (`reqView`, `reqShared`, which carry no flags) of a read-only transaction that does not commit. -/
def oneShotHow (how : w8) (t : TxnA) : Prop :=
  how = hwOneShot ∨ ((how = hwView ∨ how = hwShared) ∧ t.writable = false ∧ t.commit = false)

/-- The values `randomValue` makes are at most this long (`largeValue`, 4 pages). -/
def maxVal : Nat := 16384

/-- What bbolt's writes need of an operation: a created bucket's name at most `MaxKeySize` bytes
(`Tx.CreateBucketIfNotExists.spec`'s premise); a put's key at most `MaxKeySize` bytes and its entry at
most `bboltEntryMax` (`Bucket.Put.spec` fails above them, and `runOp` panics on a failed `Put`). -/
def opFits (o : EOp) : Prop :=
  (o.Kind' = kCreateBucket → o.Bucket'.length ≤ bbolt.maxKeySize) ∧
  (o.Kind' = kPut → o.Key'.length ≤ bbolt.maxKeySize ∧
    o.Key'.length + o.Val'.length ≤ bbolt.bboltEntryMax)

/-- **An operation the checker sends** in a transaction writable (`w`) or not: a kind of the model's
(`opGet` to `opDeleteBucket`); a write only in a writable transaction, a snapshot only in a read-only
one; but for the whole-database reads, a non-empty bucket name and key; a put's value non-empty and
at most `maxVal` bytes; within bbolt's limits (`opFits`). -/
def opOk (w : Bool) (o : EOp) : Prop :=
  o.Kind'.toNat ≤ kDeleteBucket.toNat ∧
  (w = false → writesA o.Kind' = false) ∧
  (w = true → o.Kind' ≠ kSnapshot) ∧
  (o.Kind' ≠ kHash ∧ o.Kind' ≠ kSnapshot → o.Bucket' ≠ [] ∧ o.Key' ≠ []) ∧
  (o.Kind' = kPut → o.Val' ≠ [] ∧ o.Val'.length ≤ maxVal) ∧
  opFits o

/-- `dataFits` after a bucket `n` within the limits is set to one whose entries are. -/
theorem dataFits_insert (D : Data) (n : GoString) (b : BktData) (hD : dataFits D)
    (hn : 0 < n.length ∧ n.length ≤ bbolt.maxKeySize)
    (hb : ∀ k v, b !! k = some v →
      0 < k.length ∧ k.length ≤ bbolt.maxKeySize ∧ k.length + v.length ≤ bbolt.bboltEntryMax) :
    dataFits (GMap.insert n b D) := by
  intro n' b' h1
  rw [GMap.lookup_insert_Some] at h1
  rcases h1 with ⟨rfl, rfl⟩ | ⟨-, h1⟩
  · exact ⟨hn.1, hn.2, hb⟩
  · exact hD n' b' h1

/-- `dataFits` after a bucket is deleted. -/
theorem dataFits_delete (D : Data) (n : GoString) (hD : dataFits D) : dataFits (GMap.delete n D) := by
  intro n' b' h1
  rw [GMap.lookup_delete_Some] at h1
  exact hD n' b' h1.2

/-- **An `opOk` operation keeps `dataFits`** (R5 of the defrag spec): it creates a bucket of a non-empty name
within `MaxKeySize`, puts a non-empty key within `MaxKeySize` and an entry within `bboltEntryMax`, or
deletes. -/
theorem applyA_fits (D : Data) (w : Bool) (o : EOp) (hD : dataFits D) (ho : opOk w o) :
    dataFits (applyA D w o).1 := by
  obtain ⟨-, -, -, hnb, -, hcb, hput⟩ := ho
  have hlen : ∀ s : GoString, s ≠ [] → 0 < s.length := fun s hs => List.length_pos_iff.2 hs
  unfold applyA
  split
  next => exact hD
  next =>
  split
  next => exact hD
  next =>
  split
  next hc =>
    have hne := hnb ⟨by rw [hc]; decide, by rw [hc]; decide⟩
    split
    next => exact hD
    next => exact dataFits_insert _ _ _ hD ⟨hlen _ hne.1, hcb hc⟩ (fun k v h => by simp at h)
  next =>
  split
  next =>
    split
    next => exact dataFits_delete _ _ hD
    next => exact hD
  next =>
  split
  next => exact hD
  next b hb =>
  have hbf := hD _ _ hb
  split
  next => exact hD
  next =>
  split
  next => exact hD
  next =>
  split
  next => exact hD
  next =>
  split
  next => exact hD
  next =>
  split
  next hc =>
    have hne := hnb ⟨by rw [hc]; decide, by rw [hc]; decide⟩
    obtain ⟨hk1, hk2⟩ := hput hc
    refine dataFits_insert _ _ _ hD ⟨hbf.1, hbf.2.1⟩ (fun k v h => ?_)
    rw [GMap.lookup_insert_Some] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact ⟨hlen _ hne.2, hk1, hk2⟩
    · exact hbf.2.2 k v h
  next =>
  split
  next =>
    refine dataFits_insert _ _ _ hD ⟨hbf.1, hbf.2.1⟩ (fun k v h => ?_)
    rw [GMap.lookup_delete_Some] at h
    exact hbf.2.2 k v h.2
  next => exact hD

/-- `runOpsA` of `opOk` operations keeps `dataFits`. -/
theorem runOpsA_fits (w : Bool) : ∀ (ops : List EOp) (D : Data), dataFits D → (∀ o ∈ ops, opOk w o) →
    dataFits (runOpsA D w ops).1
  | [], _, hD, _ => hD
  | o :: ops, D, hD, hok => by
    simp only [runOpsA]
    exact runOpsA_fits w ops _ (applyA_fits D w o hD (hok o List.mem_cons_self))
      (fun o' h => hok o' (List.mem_cons_of_mem _ h))

/-- **A transaction of `opOk` operations keeps `dataFits`** (what `tok_askCommit` takes). -/
theorem txnKeepsFits_of_opOk (t : TxnA) (h : ∀ o ∈ t.ops, opOk t.writable o) : txnKeepsFits t := by
  intro D hD
  unfold runTxnA
  split
  · exact runOpsA_fits _ _ _ hD h
  · exact hD

/-- `randomOp`'s operations are ones the checker may send. -/
theorem genOp_opOk (w : Bool) (o : EOp) (h : genOp w o) : opOk w o := by
  obtain ⟨hk, ⟨bc, hbc, hb⟩, ⟨hkl, -⟩, hv, -⟩ := h
  have hbl : o.Bucket'.length = 1 := by rw [hb]; rfl
  have hk2 : o.Key'.length ≤ 2 := by omega
  have hk0 : o.Key' ≠ [] := by intro he; rw [he] at hkl; simp at hkl
  have hb0 : o.Bucket' ≠ [] := by intro he; rw [he] at hbl; simp at hbl
  have hput : o.Kind' = kPut → o.Val' ≠ [] ∧ o.Val'.length ≤ maxVal := by
    intro hp
    rw [if_pos hp] at hv
    obtain ⟨c, n, -, h1, h2, hv'⟩ := hv
    rw [hv']
    refine ⟨?_, ?_⟩
    · intro he; have := congrArg List.length he; simp at this; omega
    · simp [maxVal]; omega
  have hval : o.Kind' = kPut → o.Val'.length ≤ 16384 := fun hp => by
    have := (hput hp).2; simpa [maxVal] using this
  refine ⟨?_, ?_, ?_, fun _ => ⟨hb0, hk0⟩, hput, ?_, ?_⟩
  · have h9 : kDeleteBucket.toNat = 9 := rfl
    cases w
    · simp at hk; omega
    · simp at hk; omega
  · intro hw; subst hw
    simp at hk
    unfold writesA
    simp only [decide_eq_false_iff_not]
    rintro (h | h | h | h) <;> rw [h] at hk <;> revert hk <;> decide
  · intro hw; subst hw; simp at hk; exact hk.2
  · intro _; rw [hbl]; decide
  · intro hp
    have := hval hp
    exact ⟨by unfold bbolt.maxKeySize; omega, by unfold bbolt.bboltEntryMax; omega⟩

/-- A session's requests after its `Begin(w)`: operations, then possibly its end, and nothing after. -/
def sessOk (w : Bool) : List Req → Prop
  | [] => True
  | .op o :: rest => opOk w o ∧ sessOk w rest
  | [.fin _] => True
  | _ => False

/-- **A connection's requests**: one transaction, view, shared view or defragmentation, or a session;
every operation `opOk`. -/
def reqsOk : List Req → Prop
  | [] => True
  | [.txn w _ ops] => ∀ o ∈ ops, opOk w o
  | [.view ops] => ∀ o ∈ ops, opOk false o
  | [.shared ops] => ∀ o ∈ ops, opOk false o
  | [.defrag _] => True
  | .begin w :: rest => sessOk w rest
  | _ => False


/-- A session's flag (`Begin(w)`), if `rs` is a session. -/
def sessW (rs : List Req) : Option Bool :=
  match rs.head? with
  | some (.begin w) => some w
  | _ => none

/-- A session's operations among `rs`, in order. -/
def sessOps (rs : List Req) : List EOp :=
  rs.filterMap fun r => match r with
    | .op o => some o
    | _ => none

/-- The transaction the requests `rs` ask to commit, if they do: a writable transaction that commits,
or a writable session whose end commits (its operations up to the end). -/
def commitTxn (rs : List Req) : Option TxnA :=
  match rs with
  | [.txn true true ops] => some ⟨true, ops, true⟩
  | .begin true :: rest =>
    match rest.getLast? with
    | some (.fin true) => some ⟨true, sessOps rest, true⟩
    | _ => none
  | _ => none

/-- An answer to a transaction of the operations `ops` is a success: `cOK`, a result per operation,
none of them a failure of the environment. -/
def txnGood (code : w8) (ops : List EOp) (rs : List ResA) : Prop :=
  code = cOK ∧ rs.length = ops.length ∧ ∀ r ∈ rs, r.code ≠ cErr

instance (code : w8) (ops : List EOp) (rs : List ResA) : Decidable (txnGood code ops rs) := by
  unfold txnGood; infer_instance

/-- A request as a tuple (for the countable instance). -/
def Req.enc : Req → Nat × Bool × Bool × List EOp × Option EOp × w64
  | .txn w c ops => (0, w, c, ops, none, 0)
  | .view ops => (1, false, false, ops, none, 0)
  | .shared ops => (2, false, false, ops, none, 0)
  | .begin w => (3, w, false, [], none, 0)
  | .op o => (4, false, false, [], some o, 0)
  | .fin c => (5, false, c, [], none, 0)
  | .defrag l => (6, false, false, [], none, l)

instance Req.countable : Pos.Countable Req :=
  .ofInjective (fun r => Pos.Countable.encode r.enc)
    (fun a b h => by
      have h := Pos.encode_inj h
      cases a <;> cases b <;> simp_all [Req.enc])

end pure

/-- An answer as a tuple (for the countable instance). -/
def Ans.enc : Ans → Nat × w8 × List ResA × Option ResA
  | .txn c rs => (0, c, rs, none)
  | .code c => (1, c, [], none)
  | .res r => (2, 0, [], some r)

instance Ans.countable : Pos.Countable Ans :=
  .ofInjective (fun a => Pos.Countable.encode a.enc)
    (fun a b h => by
      have h := Pos.encode_inj h
      cases a <;> cases b <;> simp_all [Ans.enc])

/-- A conversation's names (the slot's key; see the file header). -/
structure ConvNames where
  tok : Tok
  reqs : GName
  anss : GName
  base : GName
deriving DecidableEq

instance ConvNames.countable : Pos.Countable ConvNames :=
  .ofInjective (fun k => Pos.Countable.encode (k.tok, k.reqs, k.anss, k.base))
    (fun a b h => by
      have h := Pos.encode_inj h
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      subst h1 h2 h3 h4; rfl)

/-- The checker's bytes after which the server may claim the slot: a whole first frame. -/
def convReady (W : List w8) : Prop := ∃ b, frame b <+: W

/-! ## Frames (pure) -/

section framesP

theorem frames_append (a b : List (List w8)) : frames (a ++ b) = frames a ++ frames b := by
  simp [frames]

theorem frames_snoc (a : List (List w8)) (b : List w8) : frames (a ++ [b]) = frames a ++ frame b := by
  simp [frames]

theorem frame_length' (b : List w8) : (frame b).length = 8 + b.length :=
  github_com.mit_pdos.etcd_grove.examples.lib.remote.frame_length b

/-- A whole frame at the start of a frame followed by more bytes is that frame (bodies shorter than
`2 ^ 63`: the header determines the body's length). -/
theorem frame_prefix_app {p p' t : List w8} (hp : p.length < 2 ^ 63) (hp' : p'.length < 2 ^ 63)
    (h : frame p <+: frame p' ++ t) : p = p' := by
  obtain ⟨u, hu⟩ := h
  simp only [frame, github_com.mit_pdos.etcd_grove.examples.lib.remote.frame, List.append_assoc] at hu
  obtain ⟨h1, h2⟩ := List.append_inj hu (by simp [u64Le_length])
  have hl : p.length = p'.length :=
    github_com.mit_pdos.etcd_grove.examples.lib.remote.W64_natCast_inj (by omega) (by omega) (u64Le_inj h1)
  exact (List.append_inj h2 hl).1

/-- **The answer after `A`**: a whole frame `bd` read after the frames of the answers `A`, within the
frames of the answers `A'` (comparable with `A`, each body shorter than `2 ^ 63`), is the frame of
`A'`'s next answer. -/
theorem ans_parse {A A' : List Ans} {bd : List w8} (hcmp : A <+: A' ∨ A' <+: A)
    (hbd : bd.length < 2 ^ 63) (hb : ∀ x ∈ A', (encAns x).length < 2 ^ 63)
    (h : frames (A.map encAns) ++ frame bd <+: frames (A'.map encAns)) :
    ∃ x, A'[A.length]? = some x ∧ bd = encAns x ∧ A ++ [x] <+: A' := by
  rcases hcmp with ⟨rest, rfl⟩ | hle
  · rw [List.map_append, frames_append, List.prefix_append_right_inj] at h
    cases rest with
    | nil =>
      have := h.length_le
      simp [frames, frame_length'] at this
    | cons y r =>
      refine ⟨y, by simp, ?_, ⟨r, by simp⟩⟩
      have h' : frame bd <+: frame (encAns y) ++ frames (r.map encAns) := by
        simpa [frames] using h
      exact frame_prefix_app hbd (hb y (by simp)) h'
  · exfalso
    obtain ⟨rest, rfl⟩ := hle
    have h1 := h.length_le
    rw [List.map_append, frames_append] at h1
    simp only [List.length_append, frame_length'] at h1
    omega

end framesP

/-! ## The protocols -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- The session's base is `B` (persistent). -/
def baseIs (k : ConvNames) (B : Data) : IProp GF := monoListIdxOwn k.base 0 B

/-- A commit request carries its token's `askedCommit` of its transaction (persistent). -/
def commitAsked (k : ConvNames) (rs : List Req) : IProp GF :=
  iprop(∀ t, ⌜commitTxn rs = some t⌝ → askedCommit k.tok t)

/-- **The deposit** the checker hands the server: both events' tokens, the answers' and the base's
authorities. -/
def convDeposit (k : ConvNames) : IProp GF :=
  iprop(lpR k.tok ∗ lpC k.tok ∗ monoListAuthOwn (A := Ans) k.anss 1 [] ∗
    monoListAuthOwn (A := Data) k.base 1 [] ∗ ∃ τ, tokCall k.tok τ)

/-- The connection `cn`'s slot `γs`, keyed `k`, with its invariant (persistent). -/
def convSlot (cn : Nat) (γs : SlotNames) (k : ConvNames) : IProp GF :=
  iprop(depSlotOf (Gg := hG.goose_globalGS) cn γs k ∗
    depSlotInv (Gg := hG.goose_globalGS) cn γs convReady (convDeposit k) (fun (_ : Unit) => iprop(True)))

/-- **What the checker writes on `cn`**: the frames of its conversation's requests, request `i+1`
only once the answering end has written the frames of `i` answers (`sentLb` of the server end's bytes,
which a reader's whole-frame `recv` gives, each body shorter than `2^63`): the server, after a partial
`send`, has written no further whole frame, so it never reads a request past an answer it failed to send
(`reqP_sent_le`; #88 7455099507, superseding the lower bound of `k.anss`, #88 7454638768); each
request's body shorter than `2^63` (a Go slice's, so that a frame's header determines its body: #88
7454989840). -/
def reqP : Proto GF := fun cn W =>
  iprop(∃ (γs : SlotNames) (k : ConvNames) (rs : List Req), convSlot cn γs k ∗
    monoListLbOwn k.reqs rs ∗ ⌜W = frames (rs.map encReq) ∧ reqsOk rs⌝ ∗ commitAsked k rs ∗
    (∃ ans : List Ans, sentLb (Gg := hG.goose_globalGS) cn true (frames (ans.map encAns)) ∗
      ⌜rs.length ≤ ans.length + 1 ∧ ∀ x ∈ ans, (encAns x).length < 2 ^ 63⌝) ∗
    ⌜∀ r ∈ rs, (encReq r).length < 2 ^ 63⌝)

/-- The answer `a` to the `i`-th request `r` of `rs`, of the conversation `k` (the table of the file
header). -/
def ansFor (k : ConvNames) (rs : List Req) (i : Nat) : Req → Ans → IProp GF
  | .txn w c ops, .txn code res =>
    iprop(⌜txnGood code ops res⌝ → knownEv k.tok ⟨w, ops, c⟩ res)
  | .view ops, .txn code res =>
    iprop(⌜txnGood code ops res⌝ → knownEv k.tok ⟨false, ops, false⟩ res)
  | .shared ops, .txn code res =>
    iprop(⌜txnGood code ops res⌝ → knownEv k.tok ⟨false, ops, false⟩ res)
  | .begin _, .code c =>
    iprop(⌜c = cOK⌝ → ∃ (B : Data) (es : List Ev) (τ : Clk), baseIs k B ∗
      evDur (es ++ [.read k.tok τ]) ∗ clkLb τ ∗ ⌜B = stEnd es⌝)
  | .op _, .res x =>
    iprop(⌜x.code ≠ cErr⌝ → ∃ (w : Bool) (B : Data), ⌜sessW rs = some w⌝ ∗ baseIs k B ∗
      ⌜(runOpsA B w (sessOps (rs.take (i + 1)))).2.getLast? = some x⌝)
  | .fin c, .code code =>
    iprop(⌜c = true ∧ sessW rs = some true ∧ code = cOK⌝ → ∃ (B : Data) (es : List Ev) (τ : Clk),
      baseIs k B ∗ evDur (es ++ [.commit k.tok ⟨true, sessOps (rs.take i), true⟩ τ]) ∗ clkLb τ ∗
      ⌜stEnd es = B⌝)
  | .defrag _, .code _ => iprop(True)
  | _, _ => iprop(False)

/-- **The `i`-th answer `a` of the conversation `k`** (persistent): it answers the `i`-th request. -/
def ansOk (k : ConvNames) (i : Nat) (a : Ans) : IProp GF :=
  iprop(∃ (rs : List Req) (r : Req), monoListLbOwn k.reqs rs ∗ ⌜rs[i]? = some r⌝ ∗
    □ ansFor k rs i r a)

/-- **What the server writes on `cn`**: the frames of its conversation's answers (each body shorter
than `2^63`: a Go slice's, so that a frame's header determines its body). -/
def ansP : Proto GF := fun cn W =>
  iprop(∃ (γs : SlotNames) (k : ConvNames) (ans : List Ans), depSlotOf (Gg := hG.goose_globalGS) cn γs k ∗
    monoListLbOwn k.anss ans ∗ ⌜W = frames (ans.map encAns) ∧ ∀ x ∈ ans, (encAns x).length < 2 ^ 63⌝ ∗
    [∗list] i ↦ a ∈ ans, ansOk k i a)

/-- **The server's address `a` speaks the conversation protocol** (persistent), with the slots'
invariant. -/
def etcdapiAddr (a : GoString) : IProp GF :=
  iprop(addrProto (Gg := hG.goose_globalGS) a reqP ansP ∗ depSlotsCtx (Gg := hG.goose_globalGS))

/-- **The checker's end of a conversation** (see the file header): the connection `c`, registered
with `k`, its requests `rs` written (each body shorter than `2^63`, for `reqP`) and each answered
(`ans`, read). -/
def convC (c : GoInterface) (k : ConvNames) (rs : List Req) (ans : List Ans) : IProp GF :=
  iprop(∃ (cn : Nat) (a : GoString) (γs : SlotNames) (b : Bool),
    net.isConn c cn false a ∗ convSlot cn γs k ∗ monoListAuthOwn k.reqs 1 rs ∗ ⌜reqsOk rs⌝ ∗
    commitAsked k rs ∗
    connEnd (Gg := hG.goose_globalGS) cn false reqP ansP (frames (rs.map encReq)) (frames (ans.map encAns)) ∗
    rdlTok (Gg := hG.goose_globalGS) cn false b ∗ ⌜ans.length = rs.length⌝ ∗
    monoListLbOwn k.anss ans ∗ ([∗list] i ↦ x ∈ ans, ansOk k i x) ∗
    ⌜(∀ r ∈ rs, (encReq r).length < 2 ^ 63) ∧ ∀ x ∈ ans, (encAns x).length < 2 ^ 63⌝)

/-- A connection the checker gave up on: enough to close it. -/
def convDead (c : GoInterface) : IProp GF :=
  iprop(∃ (cn : Nat) (a : GoString), net.isConn c cn false a ∗ connIs (Gg := hG.goose_globalGS) cn)

/-- **A dialed connection**, before its registration: `dial`'s result. -/
def dialed (c : GoInterface) (a : GoString) : IProp GF :=
  iprop(∃ cn : Nat, net.isConn c cn false a ∗ connEnd (Gg := hG.goose_globalGS) cn false reqP ansP [] [] ∗
    connFresh (Gg := hG.goose_globalGS) cn false ∗ rdlTok (Gg := hG.goose_globalGS) cn false false)

instance baseIs_persistent k B : Persistent (baseIs (GF := GF) k B) := by
  unfold baseIs; infer_instance
instance commitAsked_persistent k rs : Persistent (commitAsked (GF := GF) k rs) := by
  unfold commitAsked; infer_instance
instance convSlot_persistent cn γs k : Persistent (convSlot (GF := GF) cn γs k) := by
  unfold convSlot; infer_instance
instance ansOk_persistent k i a : Persistent (ansOk (GF := GF) k i a) := by
  unfold ansOk; infer_instance
instance etcdapiAddr_persistent a : Persistent (etcdapiAddr (GF := GF) a) := by
  unfold etcdapiAddr; infer_instance
instance convDead_persistent c : Persistent (convDead (GF := GF) c) := by
  unfold convDead; infer_instance

end defs

section register
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- **A dialed connection's registration** (the checker's, after `dial`, with its token's call and
both events still to come): the slot keyed by fresh conversation names for `tok`, the deposit in it;
the checker's end of the conversation, nothing written. -/
theorem conv_register (E : CoPset) (hE : (↑netSlotN : CoPset) ⊆ E) (c : GoInterface) (a : GoString)
    (tok : Tok) (τ : Clk) :
    depSlotsCtx (Gg := hG.goose_globalGS) ∗ dialed (GF := GF) c a ∗ lpR tok ∗ lpC tok ∗ tokCall tok τ ⊢
      |={E}=> ∃ k : ConvNames, ⌜k.tok = tok⌝ ∗ convC c k [] [] := by
  iintro ⟨#Hslots, Hd, Hr, Hc, #Ht⟩
  unfold dialed
  icases Hd with ⟨%cn, #Hconn, Hend, Hfresh, Hrdl⟩
  imod mono_list_own_alloc (GF := GF) ([] : List Req) with ⟨%γq, Hq, -⟩
  imod mono_list_own_alloc (GF := GF) ([] : List Ans) with ⟨%γa, Ha, #Halb⟩
  imod mono_list_own_alloc (GF := GF) ([] : List Data) with ⟨%γb, Hb, -⟩
  imod depSlot_register (Gg := hG.goose_globalGS) E hE cn (⟨tok, γq, γa, γb⟩ : ConvNames) convReady
    (convDeposit ⟨tok, γq, γa, γb⟩) (fun (_ : Unit) => iprop(True)) $$ Hslots Hfresh [Hr Hc Ha Hb]
    with ⟨%γs, #Hof, #Hsinv, -⟩
  · unfold convDeposit
    iframe
    iexists τ
    iexact Ht
  imodintro
  iexists ⟨tok, γq, γa, γb⟩
  isplitr
  · ipureintro; rfl
  unfold convC
  iexists cn, a, γs, false
  rw [show frames (([] : List Req).map encReq) = [] from rfl,
    show frames (([] : List Ans).map encAns) = [] from rfl]
  iframe Hconn Hq Hend Hrdl Halb
  isplitr
  · unfold convSlot; iframe Hof Hsinv
  isplitr
  · ipureintro; trivial
  isplitr
  · unfold commitAsked
    iintro %t %Ht
    exact absurd Ht (by simp [commitTxn])
  isplitr
  · ipureintro; rfl
  isplitr
  · simp
    itrivial
  ipureintro; simp

/-- **Frames of answers within the server's bytes after a partial frame** (pure): the frames of `A'`
within the frames of `A` followed by a strict prefix `wp` of one more answer's frame (every body shorter
than `2 ^ 63`) are no more than `A`. -/
theorem frames_within_partial : ∀ (A' A : List Ans) (x : Ans) (wp : List w8),
    (∀ y ∈ A', (encAns y).length < 2 ^ 63) → (∀ y ∈ A, (encAns y).length < 2 ^ 63) →
    (encAns x).length < 2 ^ 63 → wp <+: frame (encAns x) → wp.length < (frame (encAns x)).length →
    frames (A'.map encAns) <+: frames (A.map encAns) ++ wp → A'.length ≤ A.length
  | [], _, _, _, _, _, _, _, _, _ => Nat.zero_le _
  | a' :: A', [], x, wp, hA', _, hx, hwp, hlt, h => by
    exfalso
    have hc : frames ((a' :: A').map encAns) = frame (encAns a') ++ frames (A'.map encAns) := by
      simp [frames]
    rw [hc] at h
    have h0 : frame (encAns a') <+: wp := (List.prefix_append _ _).trans (by simpa [frames] using h)
    have h1 : frame (encAns a') <+: frame (encAns x) ++ [] := by
      rw [List.append_nil]; exact h0.trans hwp
    have he := frame_prefix_app (hA' a' (by simp)) hx h1
    have := h0.length_le
    rw [he] at this
    omega
  | a' :: A', a :: A, x, wp, hA', hA, hx, hwp, hlt, h => by
    have hc : ∀ (b : Ans) (B : List Ans),
        frames ((b :: B).map encAns) = frame (encAns b) ++ frames (B.map encAns) := by
      intro b B; simp [frames]
    rw [hc, hc, List.append_assoc] at h
    have h1 : frame (encAns a') <+: frame (encAns a) ++ (frames (A.map encAns) ++ wp) :=
      (List.prefix_append _ _).trans h
    have he := frame_prefix_app (hA' a' (by simp)) (hA a (by simp)) h1
    rw [he, List.prefix_append_right_inj] at h
    have := frames_within_partial A' A x wp (fun y hy => hA' y (by simp [hy]))
      (fun y hy => hA y (by simp [hy])) hx hwp hlt h
    simp; omega

/-- **The server's bound from the requests read** (for `serveSession`): the requests `rs` of a prefix
`W` the protocol allows on the connection `cn` of slot `γs`, keyed `k`, are at most one more than the
answers whose frames the server's end has written, `A` and a strict prefix `wp` of one more answer's
frame (`frames_within_partial`; every body shorter than `2 ^ 63`). -/
theorem reqP_sent_le (cn : Nat) (γs : SlotNames) (k : ConvNames) (A : List Ans) (x : Ans) (wp W : List w8)
    (hA : ∀ y ∈ A, (encAns y).length < 2 ^ 63) (hx : (encAns x).length < 2 ^ 63)
    (hwp : wp <+: frame (encAns x)) (hlt : wp.length < (frame (encAns x)).length) :
    ⊢ depSlotOf (Gg := hG.goose_globalGS) cn γs k -∗
      sendTok (Gg := hG.goose_globalGS) cn true ansP (frames (A.map encAns) ++ wp) -∗
      reqP (GF := GF) cn W -∗
      sendTok (Gg := hG.goose_globalGS) cn true ansP (frames (A.map encAns) ++ wp) ∗
      ∃ rs : List Req, monoListLbOwn k.reqs rs ∗ commitAsked k rs ∗
        ⌜W = frames (rs.map encReq) ∧ reqsOk rs ∧ rs.length ≤ A.length + 1 ∧
          ∀ r ∈ rs, (encReq r).length < 2 ^ 63⌝ := by
  iintro #Hof Hs HP
  unfold reqP
  icases HP with ⟨%γs', %k', %rs, #Hslot, #Hlb, ⟨%Hw, %Hok⟩, #Hask, ⟨%ans', #Hsl, ⟨%Hle, %Hb'⟩⟩, %Hbr⟩
  unfold convSlot
  icases Hslot with ⟨#Hof', -⟩
  icases depSlotOf_agree (Gg := hG.goose_globalGS) cn γs γs' k k' $$ Hof Hof' with %Hag
  obtain ⟨rfl, rfl⟩ := Hag
  icases sendTok_sentLb_prefix (Gg := hG.goose_globalGS) cn true ansP _ _ $$ Hs Hsl with %Hpre
  have hl := frames_within_partial ans' A x wp Hb' hA hx hwp hlt Hpre
  iframe Hs
  iexists rs
  iframe Hlb Hask
  ipureintro
  exact ⟨Hw, Hok, by omega, Hbr⟩

/-- `reqP_sent_le` with nothing partial: the frames of `A` written whole. -/
theorem reqP_sent_le_whole (cn : Nat) (γs : SlotNames) (k : ConvNames) (A : List Ans) (W : List w8)
    (hA : ∀ y ∈ A, (encAns y).length < 2 ^ 63) :
    ⊢ depSlotOf (Gg := hG.goose_globalGS) cn γs k -∗
      sendTok (Gg := hG.goose_globalGS) cn true ansP (frames (A.map encAns)) -∗
      reqP (GF := GF) cn W -∗
      sendTok (Gg := hG.goose_globalGS) cn true ansP (frames (A.map encAns)) ∗
      ∃ rs : List Req, monoListLbOwn k.reqs rs ∗ commitAsked k rs ∗
        ⌜W = frames (rs.map encReq) ∧ reqsOk rs ∧ ∀ r ∈ rs, (encReq r).length < 2 ^ 63⌝ := by
  iintro #Hof Hs HP
  unfold reqP
  icases HP with ⟨%γs', %k', %rs, #Hslot, #Hlb, ⟨%Hw, %Hok⟩, #Hask, -, %Hbr⟩
  unfold convSlot
  icases Hslot with ⟨#Hof', -⟩
  icases depSlotOf_agree (Gg := hG.goose_globalGS) cn γs γs' k k' $$ Hof Hof' with %Hag
  obtain ⟨rfl, rfl⟩ := Hag
  iframe Hs
  iexists rs
  iframe Hlb Hask
  ipureintro
  exact ⟨Hw, Hok, Hbr⟩

end register

end bbolt_etcdapi
end EtcdGrove
end Perennial
