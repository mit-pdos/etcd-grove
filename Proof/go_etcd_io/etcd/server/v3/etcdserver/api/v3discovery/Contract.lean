/-
**What `v3discovery`'s calls take of the discovery service** (`JoinCluster` and what it calls): the client's calls and
watches are of an etcd KV `γ` (`discCli`), every state of which obeys the discovery data's law (`discLaw`, `Reg.lean`),
which the caller can read (`discReads`) and register in (`discPuts`). Nothing here says that a call succeeds. Lean-first
(discovery, 2026-12-28).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.ClientErrReadable
public import Proof.context.WatchCtxBackground
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Reg
public import Proof.go_etcd_io.etcd.client.v3.KVWatcher
public import Proof.go_etcd_io.etcd.client.v3.InvClientClose
public import Proof.go_etcd_io.etcd.client.v3.InvClientNew
public import Proof.go_etcd_io.etcd.client.v3.InvOp
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.IDStr
public import Proof.github_com.jonboulle.clockwork.Defs
public import Spec.go_uber_org.zap.Defs
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InvSsHandler

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3discovery

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery client
  go_etcd_io.etcd.server.v3.etcdserver

section tmo
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- The request timeout of the `*DiscoveryConfig` `dc`. -/
abbrev discTmo (dc : Loc) : Loc :=
  structFieldRef go_etcd_io.etcd.client.v3.ConfigSpec go!"RequestTimeout" (structFieldRef DiscoveryConfig go!"ConfigSpec" dc)

end tmo

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A watcher of the KV `γ` under `context.Background()`** (persistent): `kvWatcherW` at that context, which is all
`waitPeers` watches under (`bgWatcher_of_kvWatcherW`). -/
def bgWatcher (w : Loc) (γ : KVNames) : IProp GF :=
  iprop(□ ∀ (key : GoString) (opts_sl : GoSlice) (opts : List (OpFull → OpFull)) (rev : w64) (Q : KVState → IProp GF),
    {{ optsAt opts_sl opts ∗
        ⌜(opWatchModel key opts).isRangeWatchP rev = true ∧ ¬ opWatchPanics key opts ∧
          1 ≤ sint.Z rev ∧ watchSizeOk (opWatchModel key opts)⌝ ∗
        □ (AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
          <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) }}
      (App (App (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.watcher.ty @!!
          go!"Watch")) (Val #(GoInterface.ok _root_.Perennial.context.backgroundCtxVal))) (Val #key)) (Val #opts_sl))
    {{ (ch : Loc) (γw : EtcdWatchNames), RET #ch;
        isSpsc γw.spsc ch (watchStateElemPD γ γw (opWatchModel key opts).watchNorm Q iprop(True))
          (fun _ => iprop(True)) ∗
        spscConsumer γw.spsc ([] : List go_etcd_io.etcd.client.v3.WatchResponse) ∗
        monoListIdxOwn γw.cur 0 (rev - W64 1) }})

instance bgWatcher_persistent (w : Loc) (γ : KVNames) : Persistent (bgWatcher (GF := GF) w γ) := by
  unfold bgWatcher; infer_instance

theorem bgWatcher_of_kvWatcherW [_root_.Perennial.context.Assumptions] (w : Loc) (γ : KVNames) :
    kvWatcherW (GF := GF) w γ ⊢ |==> bgWatcher w γ := by
  iintro #Hw
  imod EtcdGrove.context.watchCtx_background (GF := GF) with ⟨%s, #Hc⟩
  imodintro
  unfold bgWatcher
  imodintro
  iintro %key %opts_sl %opts %rev %Q !> %Φ ⟨#Ho, %Hr, #Hau⟩ HΦ
  iunfold kvWatcherW at Hw
  iapply Hw $$ %_root_.Perennial.context.backgroundCtxVal %s %none %key %opts_sl %opts %rev %Q [] HΦ
  iframe #
  isplitr
  · iapply metadata.outMD_background
  · ipureintro; exact Hr

/-- **The client `cl` of the KV `γ`** (persistent): its `KV` and `Watcher` are of `γ`, and it can be closed. Unless
`dup`, a write is sent once. -/
def discCli (cl : Loc) (γ : KVNames) (dup : Bool) : IProp GF :=
  iprop((∃ api : Loc, clientF cl go!"KV" ↦□
      interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty) #api ∗ isKvW api γ none dup) ∗
    (∃ w : Loc, clientF cl go!"Watcher" ↦□ GoInterface.ok (watcherIfaceOf w) ∗ kvWatcherW w γ) ∗ clientCloseAt cl)

instance discCli_persistent (cl : Loc) (γ : KVNames) (dup : Bool) : Persistent (discCli (GF := GF) cl γ dup) := by
  unfold discCli; infer_instance

/-- **Every state the KV has been in obeys the law** of the cluster `tok` of `size` members (persistent). -/
def discLaw (γ : KVNames) (tok : GoString) (size : w64) : IProp GF :=
  iprop(□ ∀ σ : KVState, kvPast γ σ ={⊤}=∗ ⌜DiscLaw tok size σ⌝)

instance discLaw_persistent (γ : KVNames) (tok : GoString) (size : w64) :
    Persistent (discLaw (GF := GF) γ tok size) := by
  unfold discLaw; infer_instance

/-- **The caller's read update**: each state read is, after the read, one of the KV's past, at the revision `n` or later. -/
def discReadAU (γ : KVNames) (n : Nat) : IProp GF :=
  iprop(∃ Q : KVState → IProp GF, □ (AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
    <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) ∗ □ ∀ σ : KVState, Q σ ={⊤}=∗ kvPast γ σ ∗ ⌜n ≤ σ.rev⌝)

instance discReadAU_persistent (γ : KVNames) (n : Nat) : Persistent (discReadAU (GF := GF) γ n) := by
  unfold discReadAU; infer_instance

/-- **The caller can read the KV** (persistent): it has been in some state, and a read made after the KV was in `σ` sees
`σ`'s revision or a later one. -/
def discReads (γ : KVNames) : IProp GF :=
  iprop((∃ σ : KVState, kvPast γ σ) ∗ □ ∀ σ : KVState, kvPast γ σ ={⊤}=∗ discReadAU γ σ.rev)

instance discReads_persistent (γ : KVNames) : Persistent (discReads (GF := GF) γ) := by
  unfold discReads; infer_instance

/-- `Put(key, v)`, as the server applies it. -/
def regPut (key v : GoString) : KVOp := .put (putKeyOp key v)

/-- **The caller lets this member register `v` at `key`, any number of times** (persistent: `registerSelf` repeats a
`Put` that failed, which may have taken effect, and a member restarted after a crash registers again): the state after
each `Put` is one of the KV's past, so it obeys the law. -/
def discPuts (γ : KVNames) (key v : GoString) : IProp GF :=
  iprop(∃ Q : KVState → IProp GF, □ (AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
    <{ etcdKV γ (kvOpStep (regPut key v) σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }>) ∗
    □ ∀ σ : KVState, Q σ ={⊤}=∗ kvPast γ (kvOpStep (regPut key v) σ))

instance discPuts_persistent (γ : KVNames) (key v : GoString) : Persistent (discPuts (GF := GF) γ key v) := by
  unfold discPuts; infer_instance

/-- **`ms` are the registrations the KV had at its revision `c`**, in creation order (persistent). -/
def regsAt (γ : KVNames) (tok : GoString) (size : w64) (c : Nat) (ms : List memberInfo) : IProp GF :=
  iprop(∃ σ : KVState, kvPast γ σ ∗ ⌜DiscLaw tok size σ ∧ c ≤ σ.rev ∧ IsRegs tok σ c ms⌝)

instance regsAt_persistent (γ : KVNames) (tok : GoString) (size : w64) (c : Nat) (ms : List memberInfo) :
    Persistent (regsAt (GF := GF) γ tok size c ms) := by
  unfold regsAt; infer_instance

/-- The texts of the first `size` registrations, joined by `,`: the `--initial-cluster` of a cluster of `size`. -/
def clusterText (size : w64) (ms : List memberInfo) : GoString :=
  (go!"," : GoString).intercalate ((ms.take (sint.nat size)).map (·.peerURLsMap'))

theorem clusterText_prefix {size : w64} {ms ms' : List memberInfo} (h : ms <+: ms') (hl : sint.nat size ≤ ms.length) :
    clusterText size ms = clusterText size ms' := by
  obtain ⟨t, rfl⟩ := h
  unfold clusterText
  rw [List.take_append_of_le_length hl]

/-- **What a successful `JoinCluster` returned**: the text of the first `size` registrations, in creation order, of a
state of the KV with at least `size`, among them this member's, `config` at `key`. Every member of the cluster that
succeeds returns the same text (`joined_agree`). -/
def joined (γ : KVNames) (tok : GoString) (size : w64) (key config s : GoString) : IProp GF :=
  iprop(∃ (c : Nat) (ms : List memberInfo), regsAt γ tok size c ms ∗
    ⌜sint.nat size ≤ ms.length ∧ s = clusterText size ms ∧
      ∃ m ∈ ms.take (sint.nat size), m.peerRegKey' = key ∧ m.peerURLsMap' = config⌝)

instance joined_persistent (γ : KVNames) (tok : GoString) (size : w64) (key config s : GoString) :
    Persistent (joined (GF := GF) γ tok size key config s) := by
  unfold joined; infer_instance

/-- **What a successful `GetCluster` returned**: the text of the first `size` registrations, in creation order, of a state of
the KV with at least `size`. -/
def clusterGot (γ : KVNames) (tok : GoString) (size : w64) (s : GoString) : IProp GF :=
  iprop(∃ (c : Nat) (ms : List memberInfo), regsAt γ tok size c ms ∗
    ⌜sint.nat size ≤ ms.length ∧ s = clusterText size ms⌝)

instance clusterGot_persistent (γ : KVNames) (tok : GoString) (size : w64) (s : GoString) :
    Persistent (clusterGot (GF := GF) γ tok size s) := by
  unfold clusterGot; infer_instance

theorem joined_got (γ : KVNames) (tok : GoString) (size : w64) (key config s : GoString) :
    joined (GF := GF) γ tok size key config s ⊢ clusterGot γ tok size s := by
  unfold joined clusterGot
  iintro ⟨%c, %ms, #H, %h⟩
  iexists c, ms
  iframe H
  ipureintro; exact ⟨h.1, h.2.1⟩

omit [GooseSemantics] [GooseInterp] go_gctx hG sem in
/-- Two logs, one a prefix of the other, give the same store and the same events at every revision both have. -/
theorem kvStateOf_agree {L L' : mvcc.Log} (h : L <+: L') (lt lt' : LeaseTable) (r : Nat) (h0 : 0 < r)
    (hr : r ≤ L.length - 1) : ((kvStateOf L lt).at r).kvs = ((kvStateOf L' lt').at r).kvs ∧
      (kvStateOf L lt).revEvents r = (kvStateOf L' lt').revEvents r := by
  have hle := h.length_le
  have hst : ∀ r, r < L.length → mvcc.stateAt L r = mvcc.stateAt L' r := by
    intro r hr
    obtain ⟨t, rfl⟩ := h
    unfold mvcc.stateAt
    rw [List.take_append_of_le_length (by omega)]
  constructor
  · rw [kvStateOf_at_kvs L r hr, kvStateOf_at_kvs L' r (by omega), hst r (by omega)]
  · rw [revEvents_kvStateOf L r h0 hr, revEvents_kvStateOf L' r h0 (by omega), hst (r - 1) (by omega)]
    obtain ⟨t, rfl⟩ := h
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]

/-- Two states of the KV's past have the same store and the same events at every revision both have. -/
theorem past_agree (γ : KVNames) (σ1 σ2 : KVState) :
    kvPast (GF := GF) γ σ1 ∗ kvPast γ σ2 ⊢ ⌜∀ r, 0 < r → r ≤ σ1.rev → r ≤ σ2.rev →
      (σ1.at r).kvs = (σ2.at r).kvs ∧ σ1.revEvents r = σ2.revEvents r⌝ := by
  unfold kvPast kvPastLog
  iintro ⟨⟨%l1, %lt1, ⟨%L1, H1, %h1⟩, %hs1⟩, ⟨%l2, %lt2, ⟨%L2, H2, %h2⟩, %hs2⟩⟩
  ihave %hc := mono_list_lb_valid _ L1 L2 $$ H1 H2
  ipureintro
  subst hs1 hs2 h1 h2
  intro r h0 hr1 hr2
  rw [kvStateOf_rev] at hr1 hr2
  rcases hc with hc | hc
  · exact kvStateOf_agree (kvModel_prefix γ _ _ hc) _ _ r h0 hr1
  · obtain ⟨a, b⟩ := kvStateOf_agree (kvModel_prefix γ _ _ hc) lt2 lt1 r h0 hr2
    exact ⟨a.symm, b.symm⟩

/-- **The registrations at `c` begin those at a later `c'`.** -/
theorem regsAt_prefix (γ : KVNames) (tok : GoString) (size : w64) (c c' : Nat) (h : c ≤ c') (ms ms' : List memberInfo) :
    regsAt (GF := GF) γ tok size c ms ∗ regsAt γ tok size c' ms' ⊢ ⌜ms <+: ms'⌝ := by
  unfold regsAt
  iintro ⟨⟨%σ1, #H1, %h1⟩, ⟨%σ2, #H2, %h2⟩⟩
  ihave %ha := past_agree γ σ1 σ2 $$ [$H1 $H2]
  ipureintro
  obtain ⟨d1, l1, r1⟩ := h1
  obtain ⟨d2, l2, r2⟩ := h2
  refine IsRegs.prefix d2 h l2 ⟨r1.1, r1.2.1, fun m => ?_⟩ r2
  rw [r1.2.2, reg_agree d1 d2 ha l1 (by omega)]

/-- **All the callers that succeed return the same text.** -/
theorem clusterGot_agree (γ : KVNames) (tok : GoString) (size : w64) (s s' : GoString) :
    clusterGot (GF := GF) γ tok size s ∗ clusterGot γ tok size s' ⊢ ⌜s = s'⌝ := by
  unfold clusterGot
  iintro ⟨⟨%c1, %m1, #H1, %h1⟩, ⟨%c2, %m2, #H2, %h2⟩⟩
  rcases Nat.le_total c1 c2 with h | h
  · ihave %hp := regsAt_prefix γ tok size c1 c2 h m1 m2 $$ [$H1 $H2]
    ipureintro
    rw [h1.2, h2.2]; exact clusterText_prefix hp h1.1
  · ihave %hp := regsAt_prefix γ tok size c2 c1 h m2 m1 $$ [$H2 $H1]
    ipureintro
    rw [h1.2, h2.2]; exact (clusterText_prefix hp h2.1).symm

/-- **All the members that succeed return the same text.** -/
theorem joined_agree (γ : KVNames) (tok : GoString) (size : w64) (key config s key' config' s' : GoString) :
    joined (GF := GF) γ tok size key config s ∗ joined γ tok size key' config' s' ⊢ ⌜s = s'⌝ :=
  (sep_mono (joined_got γ tok size key config s) (joined_got γ tok size key' config' s')).trans
    (clusterGot_agree γ tok size s s')

/-! ## A call's options -/

theorem optsAt_one (sl : GoSlice) (f : GoFunc) (g : OpFull → OpFull) :
    (sl ↦*□ [f] ∗ optSpec f g : IProp GF) ⊢ optsAt sl [g] := by
  iintro ⟨#Hs, #Hf⟩
  iunfold optsAt
  iexists [f]
  iframe Hs
  isplitl []
  · ipureintro; rfl
  iintro !> %i %a %b %h1 %h2
  match i, h1, h2 with
  | 0, h1, h2 => cases h1; cases h2; iexact Hf
  | i + 1, h1, h2 => simp at h1

theorem optsAt_two (sl : GoSlice) (f f' : GoFunc) (g g' : OpFull → OpFull) :
    (sl ↦*□ [f, f'] ∗ optSpec f g ∗ optSpec f' g' : IProp GF) ⊢ optsAt sl [g, g'] := by
  iintro ⟨#Hs, #Hf, #Hf'⟩
  iunfold optsAt
  iexists [f, f']
  iframe Hs
  isplitl []
  · ipureintro; rfl
  iintro !> %i %a %b %h1 %h2
  match i, h1, h2 with
  | 0, h1, h2 => cases h1; cases h2; iexact Hf
  | 1, h1, h2 => cases h1; cases h2; iexact Hf'
  | i + 2, h1, h2 => simp at h1

/-! ## The `*discovery` -/

/-- **The `*discovery` `d`** of the member `id` of the cluster `tok`, a client of the KV `γ`, whose configuration `dc` has
the request timeout `t` (borrowed at `dq`). It counts its retries. -/
def ownDisc (d dc : Loc) (dq : DFrac) (t : w64) (tok : GoString) (id : w64) (γ : KVNames) (dup : Bool) : IProp GF :=
  iprop(∃ (lg cl : Loc) (clk : GoInterface) (n : w64),
    "#Hlg" ∷ structFieldRef discovery go!"lg" d ↦□ lg ∗ "#Hlgo" ∷ zapLoggerOk lg ∗
    "#Htok" ∷ structFieldRef discovery go!"clusterToken" d ↦□ tok ∗
    "#Hid" ∷ structFieldRef discovery go!"memberID" d ↦□ id ∗
    "#Hc" ∷ structFieldRef discovery go!"c" d ↦□ cl ∗ "#Hcli" ∷ discCli cl γ dup ∗
    "#Hcfg" ∷ structFieldRef discovery go!"cfg" d ↦□ dc ∗ "Htmo" ∷ discTmo dc ↦{dq} t ∗
    "#Hclk" ∷ structFieldRef discovery go!"clock" d ↦□ clk ∗ "#Hclko" ∷ clockwork.clockOk clockwork.realClock clk ∗
    "Hret" ∷ structFieldRef discovery go!"retries" d ↦ n)

/-! ## The package's errors -/

/-- **The package's error variables** hold errors `errors.Is` takes, each with its message as its description. -/
theorem discErr_val [_root_.Perennial.errors.Assumptions] {X m : GoString} (h : (X, m) ∈ discErrMsgs) :
    discInit (GF := GF) ⊢ ∃ x : Loc,
      globalAddr X ↦□ interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x ∗
      go_etcd_io.etcd.cache.v3.statusErrOk (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x) ∗
      go_etcd_io.etcd.cache.v3.descIs (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x) m := by
  unfold discInit
  iintro ⟨#H, -⟩
  ihave #Hx := newVars_mem h $$ H
  iunfold _root_.Perennial.errors.newVar at Hx
  icases Hx with ⟨%x, #Hg, -, #He⟩
  iexists x
  iframe Hg
  isplitl []
  · iapply errStr_statusErrOk x m
    iexact He
  · iapply (go_etcd_io.etcd.cache.v3.descIs_of_msg
      ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩ m
      (go_etcd_io.etcd.cache.v3.ptrTy_ne_etcdError _)
      (by rw [EtcdGrove.ErrorStringLeaf.noGRPC]; simp))
    unfold go_etcd_io.etcd.cache.v3.errorMsgIs
    iexact He

/-- One of the package's errors can be read. -/
theorem discErr_readable [_root_.Perennial.errors.Assumptions] {X m : GoString} (h : (X, m) ∈ discErrMsgs) (v : GoInterface) :
    discInit (GF := GF) ⊢ globalAddr X ↦□ v -∗ errReadable v := by
  unfold discInit
  iintro ⟨#H, -⟩ #Hv
  iapply errReadable_newVar X m v
  iframe Hv
  iapply newVars_mem h $$ H

theorem discErr_ok [_root_.Perennial.errors.Assumptions] {X m : GoString} (h : (X, m) ∈ discErrMsgs) :
    discInit (GF := GF) ⊢ ∃ x : Loc,
      globalAddr X ↦□ interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x ∗
      go_etcd_io.etcd.cache.v3.statusErrOk (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x) := by
  iintro #H
  ihave ⟨%x, #Hg, #Hs, -⟩ := discErr_val h $$ H
  iexists x
  iframe #

/-- The message of `ErrFullCluster`. -/
def fullMsg : GoString := go!"discovery: cluster is full"

theorem fullMsg_mem : ((ErrFullCluster, fullMsg) : GoString × GoString) ∈ discErrMsgs := by
  simp [discErrMsgs, fullMsg]

/-- **An error `errors.Is` tells from `ErrFullCluster`** (persistent): one a program can read, not that error, nor one with its description. -/
def notFull (err : GoInterface) : IProp GF :=
  iprop(errReadable err ∗ go_etcd_io.etcd.cache.v3.statusErrOk err ∗
    (∃ v : GoInterface, globalAddr ErrFullCluster ↦□ v ∗ ⌜err ≠ v⌝) ∗
    ∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs err m ∗ ⌜m ≠ fullMsg⌝)

instance notFull_persistent (err : GoInterface) : Persistent (notFull (GF := GF) err) := by
  unfold notFull; infer_instance

/-- The package's other errors. -/
theorem discErr_notFull [_root_.Perennial.errors.Assumptions] {X m : GoString} (h : (X, m) ∈ discErrMsgs)
    (hm : m ≠ fullMsg) (v : GoInterface) : discInit (GF := GF) ⊢ globalAddr X ↦□ v -∗ notFull v := by
  iintro #H #Hv
  ihave ⟨%x, #Hg, #Hs, #Hd⟩ := discErr_val h $$ H
  ihave ⟨%y, #Hf, -, -⟩ := discErr_val fullMsg_mem $$ H
  iunfold discInit at H
  icases H with ⟨#Hl, -⟩
  ihave #H1 := newVars_mem h $$ Hl
  ihave #H2 := newVars_mem fullMsg_mem $$ Hl
  ihave %hne := _root_.Perennial.errors.newVar_ne X ErrFullCluster m fullMsg hm _ _ $$ H1 H2 Hv Hf
  icombine Hv Hg gives %he
  subst he
  iunfold notFull
  isplitl []
  · iapply errReadable_newVar X m _
    iframe H1 Hv
  iframe Hs
  isplitl []
  · iexists _
    iframe Hf
    ipureintro; exact hne
  · iexists m
    iframe Hd
    ipureintro; exact hm

/-- An error's description, `ErrFullCluster`'s that of the package. -/
theorem err_desc [_root_.Perennial.errors.Assumptions] (err : GoInterface) :
    discInit (GF := GF) ⊢ go_etcd_io.etcd.cache.v3.statusErrOk err -∗ ∃ m v : _, go_etcd_io.etcd.cache.v3.descIs err m ∗
      globalAddr ErrFullCluster ↦□ (v : GoInterface) ∗ ⌜err = v → m = fullMsg⌝ := by
  iintro #H #Hs
  ihave ⟨%y, #Hf, -, #Hd⟩ := discErr_val fullMsg_mem $$ H
  by_cases he : err = interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #y
  · subst he
    iexists fullMsg, _
    iframe Hd Hf
    ipureintro; exact fun _ => rfl
  · ihave ⟨%m, #Hm⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hs
    iexists m, _
    iframe Hm Hf
    ipureintro; exact fun h => absurd h he

/-- An error `errors.Is` takes for another of the package's errors. -/
theorem is_notFull [_root_.Perennial.errors.Assumptions] {X msg : GoString} (h : (X, msg) ∈ discErrMsgs)
    (hm : msg ≠ fullMsg) (err v vf : GoInterface) (m : GoString)
    (hor : err = v ∨ m = msg) (hf : err = vf → m = fullMsg) :
    discInit (GF := GF) ⊢ errReadable err -∗ go_etcd_io.etcd.cache.v3.statusErrOk err -∗ go_etcd_io.etcd.cache.v3.descIs err m -∗
      globalAddr ErrFullCluster ↦□ vf -∗ globalAddr X ↦□ v -∗ notFull err := by
  iintro #H #Hr #Hs #Hd #Hf #Hv
  by_cases he : err = v
  · subst he
    iapply discErr_notFull h hm $$ H Hv
  · obtain rfl : m = msg := hor.resolve_left he
    iunfold notFull
    iframe Hr Hs
    isplitl []
    · iexists vf
      iframe Hf
      ipureintro; exact fun h => hm (hf h)
    · iexists m
      iframe Hd
      ipureintro; exact hm

/-- **An error of `checkCluster`** called at the revision `r₀`: `ErrFullCluster`, with the size and the registrations at a later
revision, at least `size`; or an error `errors.Is` tells from it. -/
def checkErr (γ : KVNames) (tok : GoString) (size : w64) (r₀ : Nat) (cls : Loc) (n : w64) (err : GoInterface) : IProp GF :=
  iprop((globalAddr ErrFullCluster ↦□ err ∗ ⌜err ≠ GoInterface.nil ∧ n = size⌝ ∗ ∃ (c : Nat) (ms : List memberInfo),
      ownCls cls tok ms ∗ regsAt γ tok size c ms ∗ ⌜r₀ ≤ c ∧ sint.nat size ≤ ms.length⌝) ∨ notFull err)

theorem checkErr_ne (γ : KVNames) (tok : GoString) (size : w64) (r₀ : Nat) (cls : Loc) (n : w64) (err : GoInterface) :
    checkErr (GF := GF) γ tok size r₀ cls n err ⊢ ⌜err ≠ GoInterface.nil⌝ := by
  unfold checkErr notFull
  iintro (⟨-, %h, -⟩ | ⟨#h, -⟩)
  · ipureintro; exact h.1
  · iapply errReadable_ne; iexact h

/-- `checkCluster`'s errors can be read. -/
theorem checkErr_readable [_root_.Perennial.errors.Assumptions] (γ : KVNames) (tok : GoString) (size : w64) (r₀ : Nat) (cls : Loc)
    (n : w64) (err : GoInterface) : discInit (GF := GF) ⊢ checkErr γ tok size r₀ cls n err -∗ errReadable err := by
  unfold checkErr notFull
  iintro #H (⟨#Hv, -⟩ | ⟨#h, -⟩)
  · iunfold discInit at H
    icases H with ⟨#Hl, -⟩
    iapply errReadable_newVar ErrFullCluster fullMsg err
    iframe Hv
    iapply newVars_mem fullMsg_mem $$ Hl
  · iexact h

end defs

end v3discovery
end EtcdGrove
end Perennial
