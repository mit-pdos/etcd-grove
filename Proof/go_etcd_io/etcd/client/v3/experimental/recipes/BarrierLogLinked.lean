/- The only puts under the barrier prefix in this run have a single key
and revision. A successful Hold identifies both. Wait or Release witnesses
its absence, so a later linearizable prefix read returns zero entries. -/
module

public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.PrefixClearLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipes

open Iris Iris.BI Iris.ProofMode client mvcc txn
open go_etcd_io.etcd.cache.v3 (statusErrOk)

/-- In the observed log at most one revision puts any key under pfx,
and all these puts name the same key. Other prefixes remain unrestricted. -/
def prefixOnce (pfx : GoString) (L : Log) : Prop :=
  ∃ (j : Nat) (k : GoString), ∀ i cs, L[i]? = some cs → ∀ k' v l,
    Change.put k' v l ∈ cs → pfx <+: k' → k' = k ∧ i = j

theorem prefixOnce_mono {pfx : GoString} {L L' : Log}
    (hL : L <+: L') (hp : prefixOnce pfx L') : prefixOnce pfx L := by
  obtain ⟨xs, rfl⟩ := hL
  obtain ⟨j, k, hp⟩ := hp
  refine ⟨j, k, fun i cs he => hp i cs ?_⟩
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).choose]
  exact he

def noPrefixPut (pfx : GoString) (cs : List Change) : Prop :=
  ∀ k v l, Change.put k v l ∈ cs → ¬ pfx <+: k

theorem prefixOnce_first (key : GoString) (L : Log) (hL : ∀ cs ∈ L, noPrefixPut key cs)
    (v : GoString) (l : w64) : prefixOnce key (L ++ [[Change.put key v l]]) := by
  refine ⟨L.length, key, ?_⟩
  intro i cs he k val lease hm hk
  by_cases hi : i < L.length
  · rw [List.getElem?_append_left hi] at he
    exact False.elim (hL cs (List.mem_of_getElem? he) k val lease hm hk)
  have hi' : i = L.length := by
    have hn := (List.getElem?_eq_some_iff.mp he).choose
    simp at hn; omega
  subst i
  simp at he
  subst cs
  simp at hm
  exact ⟨hm.1, rfl⟩

theorem prefixOnce_append (pfx : GoString) (L rest : Log)
    (hp : prefixOnce pfx L) (hr : ∀ cs ∈ rest, noPrefixPut pfx cs) :
    prefixOnce pfx (L ++ rest) := by
  obtain ⟨j, k, hp⟩ := hp
  refine ⟨j, k, ?_⟩
  intro i cs he k' v l hm hk
  by_cases hi : i < L.length
  · rw [List.getElem?_append_left hi] at he
    exact hp i cs he k' v l hm hk
  rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at he
  exact False.elim (hr cs (List.mem_of_getElem? he) k' v l hm hk)

theorem noPrefixPut_deletes (pfx : GoString) (s : List EtcdKv) :
    noPrefixPut pfx (s.map fun v => Change.del v.key) := by
  intro k v l hm
  simp at hm

/-- A fresh prefix, the actual Hold put and any subsequent sequence of
unrelated writes or deletions meet the log condition. -/
theorem prefixOnce_barrier (key : GoString) (before after : Log)
    (hb : ∀ cs ∈ before, noPrefixPut key cs) (ha : ∀ cs ∈ after, noPrefixPut key cs) :
    prefixOnce key (before ++ [[Change.put key [] (W64 0)]] ++ after) :=
  prefixOnce_append key _ after (prefixOnce_first key before hb _ _) ha

theorem prefixOnce_fresh (key : GoString) (L : Log) (hL : ∀ cs ∈ L, noPrefixPut key cs) :
    prefixOnce key L :=
  ⟨0, key, fun _ cs he k v l hm hk =>
    False.elim (hL cs (List.mem_of_getElem? he) k v l hm hk)⟩

/-- The guarded create executed by Hold establishes the log condition on
a fresh prefix whether the comparison succeeds or fails. -/
theorem prefixOnce_hold (key : GoString) (σ : KVState)
    (hf : ∀ cs ∈ σ.changes, noPrefixPut key cs) :
    prefixOnce key ([] :: (kvOpStep (.txn (txnWireOf (newKeyTxn key [] (W64 0)))) σ).changes) := by
  have h : ∀ cs ∈ ([] :: σ.changes), noPrefixPut key cs := by
    intro cs hm
    rcases List.mem_cons.mp hm with rfl | hm
    · simp [noPrefixPut]
    exact hf cs hm
  have hb : ∀ b r,
      prefixOnce key ([] :: (σ.commit
        (srvOps σ.kvs r σ.kvs ((txnWireOf (newKeyTxn key [] (W64 0))).branch b)).1).changes) := by
    intro b r
    cases b
    · exact prefixOnce_fresh key _ h
    simp [TxnModel.branch, txnWireOf, opWire, newKeyTxn, srvOps, srvOp, KVState.commit]
    exact prefixOnce_first key _ h [] (W64 0)
  simp only [kvOpStep]
  split
  · exact hb _ _
  exact prefixOnce_fresh key _ h

/-- Post-Hold operations can delete any key or release any lease. Puts,
including those nested in a server transaction, must avoid this prefix. -/
def outsidePrefix (key : GoString) : KVOp → Prop
  | .put o => ¬ key <+: o.key
  | .txn t => ∀ b k, k ∈ opsPutKeys (t.branch b) → ¬ key <+: k
  | _ => True

theorem prefixOnce_step (key : GoString) (op : KVOp) (ho : outsidePrefix key op)
    (σ : KVState) (h : prefixOnce key ([] :: σ.changes)) :
    prefixOnce key ([] :: (kvOpStep op σ).changes) := by
  have hc : ∀ cs, noPrefixPut key cs → prefixOnce key ([] :: (σ.commit cs).changes) := by
    intro cs hs
    unfold KVState.commit
    split
    · exact h
    exact prefixOnce_append key _ [cs] h (by simpa)
  cases op with
  | range _ => exact h
  | put o =>
    simp only [kvOpStep]
    split
    · exact h
    split
    · exact h
    apply hc
    intro k v l hm
    simp [putChangeOf] at hm
    rw [hm.1]
    exact ho
  | deleteRange o => exact hc _ (noPrefixPut_deletes key _)
  | txn t =>
    simp only [kvOpStep]
    split
    · apply hc
      intro k v l hm
      exact ho _ k (concurrency.srvOps_put_mem σ.kvs _ k v l σ.kvs _ hm)
    exact h
  | leaseGrant id ttl =>
    simp only [kvOpStep]
    split <;> exact h
  | leaseRevoke id =>
    simp only [kvOpStep]
    split
    · exact hc (revokeChanges σ.kvs id) (noPrefixPut_deletes key _)
    exact h

theorem prefixOnce_of_hold (key : GoString) (h : w64) (L : Log)
    (hh : 0 ≤ sint.Z h) (hlen : L.length < 2^63) (hj : sint.nat h < L.length)
    (u : EtcdKv) (hu : u ∈ stateAt L (sint.nat h)) (huk : u.key = key)
    (hum : u.modRev = h) (hp : prefixOnce key L) : prefixPuts key h key L := by
  obtain ⟨cs, val, lease, he, hput⟩ := mod_put L hlen _ hj u hu
  rw [huk] at hput
  rw [hum, show uint.nat h = sint.nat h by word] at he
  obtain ⟨j, k, H⟩ := hp
  obtain ⟨rfl, rfl⟩ := H _ cs he key val lease hput (List.prefix_refl key)
  intro i ds hd k' v l hm hk
  obtain ⟨heq, hi⟩ := H i ds hd k' v l hm hk
  exact ⟨heq, Nat.le_of_eq hi⟩

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- Expose the log seen by a successful Get and the length of its actual
response slice. The restriction only covers revisions through the Get. -/
def barrierReadLog (γ : KMNames) (key : GoString) (r : w64) (resp : Loc) : IProp GF :=
  iprop(∃ (R : w64) (L : Log) (sl : GoSlice), getRespRev resp R ∗ kmLog γ L ∗
    structFieldRef go_etcd_io.etcd.client.v3.GetResponse go!"Kvs" resp ↦□ sl ∗
    ⌜sint.Z r ≤ sint.Z R ∧ sint.nat R < L.length ∧
      (prefixOnce key (L.take (sint.nat R + 1)) → sl.len = W64 0)⌝)

theorem barrierReadLog_of_prefixRead (γ : KMNames) (key : GoString) (h r : w64)
    (resp : Loc) (hle : sint.Z h ≤ sint.Z r) :
    keyCreatedAt (GF := GF) (EM := etcdModelOfKV γ) key key [] (W64 0) h ∗
      etcdAbsent (EM := etcdModelOfKV γ) key key r ∗
      prefixRead (EM := etcdModelOfKV γ) key r resp ⊢
      barrierReadLog γ key r resp := by
  unfold keyCreatedAt etcdAbsent prefixRead
  iintro ⟨⟨-, %us, #Hus, %Hu⟩, ⟨%t, #Ht, %Ha⟩,
    %R, %s, %sl, %m, #Hrev, -, #Hs, #Hsl, -, -, %Hlen⟩
  obtain ⟨hh, -, u, hu, huk, -, hum, -⟩ := Hu
  ihave %Hprev := etcdState_modrev_persist (self := etcdModelOfKV γ) R r key s t $$ [$Hs $Ht]
  ihave ⟨%Lh, #Hh, %Hhstate⟩ := kmEtcdState_elim γ h key us $$ Hus
  ihave ⟨%LR, #HR, %HRstate⟩ := kmEtcdState_elim γ R key s $$ Hs
  ihave %Hlogs := kmLog_two γ Lh LR $$ [$Hh $HR]
  obtain ⟨L, ph, pR, -, hsmall, -, he⟩ := Hlogs
  ihave #HL : kmLog (GF := GF) γ L $$ []
  · rcases he with rfl | rfl
    · iexact Hh
    · iexact HR
  unfold barrierReadLog
  iexists R, L, sl
  iframe Hrev HL Hsl
  ipureintro
  obtain ⟨hR, hlen⟩ := Hlen
  obtain ⟨-, hhl, rfl⟩ := Hhstate
  obtain ⟨hR0, hRl, rfl⟩ := HRstate
  have ih : sint.nat h < Lh.length := by word
  have iR : sint.nat R < LR.length := by word
  have iRL := Nat.lt_of_lt_of_le iR pR.length_le
  refine ⟨hR, iRL, fun hp => ?_⟩
  let B := L.take (sint.nat R + 1)
  have hB : B.length = sint.nat R + 1 := by unfold B; rw [List.length_take]; omega
  have pB : B <+: L := List.take_prefix _ _
  have ihB : sint.nat h < B.length := by word
  have iRB : sint.nat R < B.length := by omega
  have hsmallB : B.length < 2^63 := by omega
  have humem := (mem_underPfx.mp hu).1
  rw [← stateAt_of_prefix ph ih, stateAt_of_prefix pB ihB] at humem
  have hb := prefixOnce_of_hold key h B (by omega) hsmallB ihB u humem huk hum hp
  have hnil : underPfx key (stateAt LR (sint.nat R)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨hm, hk⟩ := mem_underPfx.mp hv
    rw [← stateAt_of_prefix pR iR, stateAt_of_prefix pB iRB] at hm
    obtain ⟨hvkey, hvmod⟩ := prefixPuts_mod key h key B _ hsmallB iRB (by omega) hb v hm hk
    exact Ha v (Hprev v hv (by omega) hR) hvkey
  change sint.Z sl.len = ((underPfx key (stateAt LR (sint.nat R))).length : Int) at hlen
  rw [hnil] at hlen
  simp at hlen
  word

/-- This premise concerns only puts in observed logs. It can also be
discharged directly from the application's log invariant. -/
def prefixOnceSource (γ : KMNames) (key : GoString) : IProp GF :=
  iprop(□ ∀ L : Log, kmLog γ L ={⊤}=∗ ⌜prefixOnce key L⌝)

instance prefixOnceSource_persistent (γ : KMNames) (key : GoString) :
    Persistent (prefixOnceSource (GF := GF) γ key) := by
  unfold prefixOnceSource; infer_instance

theorem prefixOnceSource_of_kmInv (γ : KMNames) (key : GoString)
    (hw : ∀ cs, γ.W cs → prefixOnce key ([] :: cs)) :
    kmInv (GF := GF) γ ⊢ prefixOnceSource γ key := by
  iintro #Hinv
  unfold prefixOnceSource
  iintro !> %L #HL
  imod kmLog_W γ L $$ Hinv HL with %HW
  imodintro
  ipureintro
  obtain ⟨cs, hcs, hp⟩ := HW
  exact prefixOnce_mono hp (hw cs hcs)

def emptyPrefixRead (resp : Loc) : IProp GF :=
  iprop(∃ sl : GoSlice, structFieldRef go_etcd_io.etcd.client.v3.GetResponse go!"Kvs" resp ↦□ sl ∗
    ⌜sl.len = W64 0⌝)

theorem barrierReadLog_empty (γ : KMNames) (key : GoString) (r : w64) (resp : Loc) :
    prefixOnceSource (GF := GF) γ key ∗ barrierReadLog γ key r resp ⊢
      |={⊤}=> emptyPrefixRead resp := by
  unfold prefixOnceSource barrierReadLog
  iintro ⟨#Hsrc, %R, %L, %sl, -, #HL, #Hsl, %H⟩
  imod Hsrc $$ %L HL with %hp
  imodintro
  unfold emptyPrefixRead
  iexists sl
  iframe Hsl
  ipureintro
  exact H.2.2 (prefixOnce_mono (List.take_prefix _ _) hp)

variable [go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- The Get in the postcheck, following a successful Hold and a successful
Wait or Release. The conditional result only restricts the actual read log. -/
theorem wp_Get_after_barrier_log [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (api : Loc) (γ : KMNames) (key : GoString) (hp : key ≠ [])
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (sl : GoSlice)
    (h r : w64) (hle : sint.Z h ≤ sint.Z r) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      isKv api γ.kv false ∗ kmInv γ ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗
      optsAt sl [withPrefixM] ∗ etcdReached (EM := etcdModelOfKV γ) r ∗
      keyCreatedAt (EM := etcdModelOfKV γ) key key [] (W64 0) h ∗
      etcdAbsent (EM := etcdModelOfKV γ) key key r ∗ ⌜key.length ≤ recipesPfxMax⌝ }}
    (App (App (App (Val #(methods (kvIfaceOf api).ty go!"Get" (kvIfaceOf api).v))
      (Val #(GoInterface.ok ci))) (Val #key)) (Val #sl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ statusErrOk err ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ (⌜err = GoInterface.nil⌝ ∗ barrierReadLog γ key r resp)) }} := by
  iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hinv, #Hctx, #He, #Ho, #Hr, #Hheld, #Ha, %Hlen⟩ HΦ
  iapply wp_Get_prefix api γ key hp ci cd sl r $$ [Hlt] [HΦ]
  · iframe Hlt
    iframe #
    ipureintro; exact Hlen
  inext
  iintro %resp %err ⟨Hlt, #Hse, Hres⟩
  iapply HΦ
  iframe Hlt Hse
  icases Hres with (%Hne | ⟨%Heq, Hread⟩)
  · ileft; ipureintro; exact Hne
  iright
  isplitr
  · ipureintro; exact Heq
  iapply barrierReadLog_of_prefixRead γ key h r resp hle $$ [$Hheld $Ha $Hread]

/-- On a run with at most one put revision and key under the prefix,
a successful postcheck returns a Kvs slice of length zero. -/
theorem wp_Get_after_barrier_clear [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (api : Loc) (γ : KMNames) (key : GoString) (hp : key ≠ [])
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (sl : GoSlice)
    (h r : w64) (hle : sint.Z h ≤ sint.Z r) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      isKv api γ.kv false ∗ kmInv γ ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗
      optsAt sl [withPrefixM] ∗ etcdReached (EM := etcdModelOfKV γ) r ∗
      keyCreatedAt (EM := etcdModelOfKV γ) key key [] (W64 0) h ∗
      etcdAbsent (EM := etcdModelOfKV γ) key key r ∗ prefixOnceSource γ key ∗
      ⌜key.length ≤ recipesPfxMax⌝ }}
    (App (App (App (Val #(methods (kvIfaceOf api).ty go!"Get" (kvIfaceOf api).v))
      (Val #(GoInterface.ok ci))) (Val #key)) (Val #sl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ statusErrOk err ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ (⌜err = GoInterface.nil⌝ ∗ emptyPrefixRead resp)) }} := by
  iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hinv, #Hctx, #He, #Ho, #Hr, #Hheld, #Ha, #Hsrc, %Hlen⟩ HΦ
  iapply wp_fupd
  iapply wp_Get_after_barrier_log api γ key hp ci cd sl h r hle $$ [Hlt] [HΦ]
  · iframe Hlt
    iframe #
    ipureintro; exact Hlen
  inext
  iintro %resp %err ⟨Hlt, #Hse, Hres⟩
  icases Hres with (%Hne | ⟨%Heq, Hread⟩)
  · imodintro
    iapply HΦ
    iframe Hlt Hse
    ileft; ipureintro; exact Hne
  imod barrierReadLog_empty γ key r resp $$ [$Hsrc $Hread] with Hempty
  imodintro
  iapply HΦ
  iframe Hlt Hse
  iright
  iframe Hempty
  ipureintro; exact Heq

end Perennial.EtcdGrove.recipes
