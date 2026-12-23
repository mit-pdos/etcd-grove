/-
Lean-first (no Rocq counterpart).

# The mirror syncer's vocabulary (#102 item 8, 2026-12-22)

`client/v3/mirror`'s `Syncer` copies the keys of a prefix: `SyncBase` sends the prefix's key-values at one
revision, in pages, on a channel; `SyncUpdates` is the client's watch of the prefix from the next revision. What the
specs say:

- **The copy** `mirrorKvs p s`: the key-values of the store `s` whose keys have the prefix `p` (with `p` empty, every
  key but the empty one: the code reads from `"\x00"`), in key order.
- **The caller's read** `Q` (`kvReadAu`: a persistent atomic read of etcd's state, made at each page's `Get`) and its law
  `mirrorReadLaw Q`: the states it reads have a revision (`1 ≤ σ.rev`) and are of one history (two of them agree at
  every revision both have reached). It is what makes pages read by different requests, possibly answered by different
  members, pages of one store.
- **The pages** (`isMirrorPages`): the `i`-th response of the channel extends the key-values accumulated before it
  (`γ.accs`: the monotone list of the accumulated copies, `[]` first) by its own. When the channel is closed, the number
  of responses is fixed (`γ.fin`).
- **The error channel** (`isMirrorErr`): an error it gives is not `nil`; closed without one, the copy accumulated by all
  the responses (`mirrorDone`) is the prefix's at the syncer's revision `R`, which etcd has reached (`mirrorBase`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.KVService
public import Proof.go_etcd_io.etcd.client.v3.InvClientNew
public import Proof.go_etcd_io.etcd.client.v3.kubernetes.ListPage
public import Proof.go_etcd_io.etcd.client.v3.mirror.Base
public import Perennial.Golang.Theory.Chan.Idioms.Spsc

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mirror

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver client

/-- **The copy of the prefix `p`** in the store `s` (see the file header). -/
def mirrorKvs (p : GoString) (s : KVStore) : List EtcdKv :=
  s.kvs.filter fun v => decide (p <+: v.key ∧ v.key ≠ [])

/-- The key `SyncBase` reads from: the prefix, or `"\x00"` for the empty one. -/
def mirrorStart (p : GoString) : GoString := if p = [] then [W8 0] else p

/-- The copy is the scope of the prefix from the start key. -/
theorem mirrorKvs_fromL [GooseExts] (p : GoString) (s : KVStore) :
    mirrorKvs p s = k8s.fromL s p true (mirrorStart p) := by
  unfold mirrorKvs k8s.fromL
  apply List.filter_congr
  intro v _
  unfold mirrorStart
  by_cases hp : p = []
  · subst hp
    have h := k8s.goStringLt_append_zero ([] : GoString) v.key
    rw [List.nil_append] at h
    simp only [k8s.kInScope, ↓reduceIte, List.nil_prefix]
    cases hk : v.key with
    | nil => simp [go.goStringLt_nil_cons]
    | cons x xs =>
      rw [hk] at h
      have := h.2 (go.goStringLt_nil_cons _ _)
      rw [decide_eq_false this]; simp
  · simp only [k8s.kInScope, ↓reduceIte, hp]
    by_cases hk : p <+: v.key
    · have h1 : v.key ≠ [] := by
        intro h; rw [h] at hk; exact hp (List.prefix_nil.1 hk)
      have h2 := k8s.prefix_not_lt _ _ hk
      simp [hk, h1, h2]
    · simp [hk]

/-- The start key has the prefix. -/
theorem mirrorStart_prefix (p : GoString) : p <+: mirrorStart p := by
  unfold mirrorStart; split
  · subst_vars; exact List.nil_prefix
  · exact List.prefix_refl _

/-- Ghost names of a `SyncBase`: its two channels, the accumulated copies, the number of responses at the end. -/
structure MirrorNames where
  resp : SpscNames
  err : SpscNames
  accs : GName
  fin : GName

/-- The syncer's revision. -/
abbrev syncerRev [GooseExts] [GoGlobalContext] [GoSemanticsFunctions] (s : Loc) : Loc :=
  structFieldRef go_etcd_io.etcd.client.v3.mirror.syncer go!"rev" s

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The `*syncer` `s`** of the client `cl` and the prefix `p` (persistent: `SyncBase` writes only `rev`). -/
def isSyncer (s cl : Loc) (p : GoString) : IProp GF :=
  iprop(structFieldRef go_etcd_io.etcd.client.v3.mirror.syncer go!"c" s ↦□ cl ∗
    structFieldRef go_etcd_io.etcd.client.v3.mirror.syncer go!"prefix" s ↦□ p)

instance isSyncer_persistent (s cl : Loc) (p : GoString) : Persistent (isSyncer (GF := GF) s cl p) := by
  unfold isSyncer; infer_instance

/-- **The client `cl`'s promoted `KV`** is etcd's KV `γ`. -/
def mirrorClient (cl : Loc) (γ : KVNames) (dup : Bool) : IProp GF :=
  iprop(∃ api : Loc, clientF cl go!"KV" ↦□
      interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty) #api ∗ isKv api γ dup)

instance mirrorClient_persistent (cl : Loc) (γ : KVNames) (dup : Bool) :
    Persistent (mirrorClient (GF := GF) cl γ dup) := by
  unfold mirrorClient; infer_instance

/-- **The states the caller's update reads are of one history** (see the file header). -/
def mirrorReadLaw (Q : KVState → IProp GF) : IProp GF :=
  iprop(□ (∀ σ : KVState, □ Q σ -∗ ⌜1 ≤ σ.rev⌝) ∗
    □ (∀ (σ₁ σ₂ : KVState) (r : Nat), □ Q σ₁ -∗ □ Q σ₂ -∗ ⌜r ≤ σ₁.rev → r ≤ σ₂.rev → σ₁.at r = σ₂.at r⌝))

instance mirrorReadLaw_persistent (Q : KVState → IProp GF) : Persistent (mirrorReadLaw Q) := by
  unfold mirrorReadLaw; infer_instance

/-- **`kvs` is the prefix's copy at the revision `R`**, which etcd has reached: a state the caller's update read. -/
def mirrorBase (Q : KVState → IProp GF) (p : GoString) (R : w64) (kvs : List EtcdKv) : IProp GF :=
  iprop(∃ σ : KVState, □ Q σ ∗ ⌜1 ≤ sint.Z R ∧ sint.Z R ≤ (σ.rev : Int) ∧ kvRevFits σ.rev ∧
    kvs = mirrorKvs p (σ.at (sint.nat R))⌝)

instance mirrorBase_persistent (Q : KVState → IProp GF) (p : GoString) (R : w64) (kvs : List EtcdKv) :
    Persistent (mirrorBase Q p R kvs) := by
  unfold mirrorBase; infer_instance

/-- **The `i`-th response**: its key-values extend the copy accumulated before it. -/
def mirrorPage (γ : MirrorNames) (i : Int) (r : Loc) : IProp GF :=
  iprop(∃ (m : RangeRespM) (acc : List EtcdKv), rangeRespMsg r m ∗ monoListIdxOwn γ.accs i.toNat acc ∗
    monoListIdxOwn γ.accs (i.toNat + 1) (acc ++ m.kvs))

/-- **All the responses are `n`** (once the goroutine is about to end). -/
def mirrorFin (γ : MirrorNames) (n : Nat) : IProp GF := dghostVar γ.fin DFrac.discard n

instance mirrorFin_persistent (γ : MirrorNames) (n : Nat) : Persistent (mirrorFin (GF := GF) γ n) := by
  unfold mirrorFin; infer_instance

theorem mirrorFin_agree (γ : MirrorNames) (n n' : Nat) :
    ⊢ mirrorFin (GF := GF) γ n -∗ mirrorFin γ n' -∗ ⌜n = n'⌝ := by
  unfold mirrorFin; iintro H1 H2
  iapply dghostVar_agree _ _ _ _ _ $$ H1 H2

/-- **The base is complete**: the copy accumulated by all the responses is the prefix's at `R`. -/
def mirrorDone (γ : MirrorNames) (Q : KVState → IProp GF) (p : GoString) (R : w64) : IProp GF :=
  iprop(∃ (n : Nat) (kvs : List EtcdKv), mirrorFin γ n ∗ monoListIdxOwn γ.accs n kvs ∗ mirrorBase Q p R kvs)

instance mirrorDone_persistent (γ : MirrorNames) (Q : KVState → IProp GF) (p : GoString) (R : w64) :
    Persistent (mirrorDone γ Q p R) := by
  unfold mirrorDone; infer_instance

/-- **`SyncBase`'s channel of responses.** -/
def isMirrorPages (γ : MirrorNames) (ch : Loc) : IProp GF :=
  isSpsc γ.resp ch (mirrorPage γ) (fun sent => mirrorFin γ sent.length)

instance isMirrorPages_persistent (γ : MirrorNames) (ch : Loc) : Persistent (isMirrorPages (GF := GF) γ ch) := by
  unfold isMirrorPages; infer_instance

/-- **`SyncBase`'s error channel.** -/
def isMirrorErr (γ : MirrorNames) (Q : KVState → IProp GF) (p : GoString) (R : w64) (ch : Loc) : IProp GF :=
  isSpsc γ.err ch (fun _ (e : GoInterface) => iprop(⌜e ≠ GoInterface.nil⌝))
    (fun sent => iprop(⌜sent ≠ []⌝ ∨ mirrorDone γ Q p R))

instance isMirrorErr_persistent (γ : MirrorNames) (Q : KVState → IProp GF) (p : GoString) (R : w64) (ch : Loc) :
    Persistent (isMirrorErr γ Q p R ch) := by
  unfold isMirrorErr; infer_instance

/-- **The receiver's end of the responses**: `n` received, their key-values together `acc`. -/
def mirrorRecv (γ : MirrorNames) (n : Nat) (acc : List EtcdKv) : IProp GF :=
  iprop(∃ rs : List Loc, spscConsumer γ.resp rs ∗ ⌜rs.length = n⌝ ∗ monoListIdxOwn γ.accs n acc)

/-- **Receiving a response**: the next page of the copy, or the channel's end. -/
theorem wp_mirror_receive (γ : MirrorNames) (ch : Loc) (n : Nat) (acc : List EtcdKv) :
    {{ isMirrorPages (GF := GF) γ ch ∗ mirrorRecv γ n acc }}
      (App (Val (chan.receive (go.GoType.PointerType go_etcd_io.etcd.client.v3.GetResponse.ty))) (Val #ch))
    {{ (r : Loc) (ok : Bool), RET (PairV #r #ok);
        if ok then iprop(∃ m : RangeRespM, rangeRespMsg r m ∗ mirrorRecv γ (n + 1) (acc ++ m.kvs))
        else iprop(⌜r = null⌝ ∗ mirrorFin γ n ∗ monoListIdxOwn γ.accs n acc) }} := by
  iintro %Φ ⟨#Hch, Hr⟩ HΦ
  iunfold mirrorRecv at Hr
  icases Hr with ⟨%rs, Hc, %Hn, #Hacc⟩
  iunfold isMirrorPages at Hch
  iapply (wp_spsc_receive (V := Loc) γ.resp ch (mirrorPage γ) (fun sent => mirrorFin γ sent.length) rs)
    $$ [$Hch $Hc]
  inext
  iintro %r %ok H
  iapply HΦ
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte]
    icases H with ⟨HR, %Hz⟩
    rw [Hn]
    iframe HR Hacc
    ipureintro; exact Hz
  · simp only [↓reduceIte]
    icases H with ⟨Hp, Hc⟩
    iunfold mirrorPage at Hp
    icases Hp with ⟨%m, %acc', #Hm, #Ha, #Hb⟩
    have hi : ((rs.length : Int)).toNat = n := by rw [Hn]; simp
    rw [hi]
    ihave %He := mono_list_idx_agree γ.accs n acc' acc $$ Ha Hacc
    subst He
    iexists m
    iframe Hm
    iunfold mirrorRecv
    iexists rs ++ [r]
    iframe Hc Hb
    ipureintro; simp [Hn]

/-- **The copy received, once both channels are done without an error**, is the prefix's at `R`. -/
theorem mirrorDone_base (γ : MirrorNames) (Q : KVState → IProp GF) (p : GoString) (R : w64) (n : Nat)
    (acc : List EtcdKv) :
    ⊢ mirrorDone γ Q p R -∗ mirrorFin γ n -∗ monoListIdxOwn γ.accs n acc -∗ mirrorBase Q p R acc := by
  iintro Hd Hf Ha
  iunfold mirrorDone at Hd
  icases Hd with ⟨%n', %kvs, Hf', Ha', Hb⟩
  ihave %Hn := mirrorFin_agree γ n' n $$ Hf' Hf
  subst Hn
  ihave %He := mono_list_idx_agree γ.accs n' kvs acc $$ Ha' Ha
  subst He
  iexact Hb

end defs

end mirror
end EtcdGrove
end Perennial
