/- A later prefix read cannot return the barrier held before Wait.
A fresh creation or another key under the prefix can still appear. -/
module

public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.BarrierQueueLinked
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.PrefixClearLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipes

open Iris Iris.BI Iris.ProofMode client
open go_etcd_io.etcd.cache.v3 (statusErrOk)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

section
variable [EM : EtcdModel GF]

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] hG [go.Semantics] in
/-- Using the Hold revision as the floor for Wait rules out the Hold revision itself. -/
theorem barrier_hold_before_wait (key : GoString) (h r : w64) (hle : sint.Z h ≤ sint.Z r) :
    keyCreatedAt (GF := GF) key key [] (W64 0) h ∗ etcdAbsent key key r ⊢
      ⌜sint.Z h < sint.Z r⌝ := by
  unfold keyCreatedAt etcdAbsent
  iintro ⟨⟨-, %s, #Hs, %Hh⟩, %t, #Ht, %Ha⟩
  by_cases heq : h = r
  · subst r
    ihave %Hst := etcdState_agree h key s t $$ [$Hs $Ht]
    obtain ⟨v, hv, hk, _⟩ := Hh.2.2
    subst t
    exact False.elim (Ha v hv hk)
  ipureintro; word

/-- The successful prefix read exposes the actual response length and a condition
on every returned record. In particular the length is zero if the only creation
in this prefix was the Hold at or before r. -/
def barrierReadAfter (key : GoString) (r : w64) (resp : Loc) : IProp GF :=
  iprop(∃ (R : w64) (s : List EtcdKv) (sl : GoSlice) (m : KvMap),
    getRespRev resp R ∗ etcdReached R ∗ □ etcdState R key s ∗
    structFieldRef go_etcd_io.etcd.client.v3.GetResponse go!"Kvs" resp ↦□ sl ∗
    sl ↦*□ (m.map Prod.snd) ∗ kvValsAt m s ∗
    ⌜sint.Z r ≤ sint.Z R ∧ sint.Z sl.len = s.length ∧
      (∀ v ∈ s, v.key = key → sint.Z r < sint.Z v.createRev) ∧
      ((∀ v ∈ s, v.key = key ∧ sint.Z v.createRev ≤ sint.Z r) → sl.len = W64 0)⌝)

theorem barrierReadAfter_of_prefix (key : GoString) (r : w64) (resp : Loc) :
    etcdAbsent (GF := GF) key key r ∗ prefixRead key r resp ⊢ barrierReadAfter key r resp := by
  unfold etcdAbsent prefixRead
  iintro ⟨⟨%t, #Ht, %Ha⟩, %R, %s, %sl, %m, #Hrev, #HR, #Hs, #Hsl, #Hps, #Hvals, %H⟩
  obtain ⟨hr, Hn⟩ := H
  ihave %Hp := etcdState_create_persist R r key s t $$ [$Hs $Ht]
  unfold barrierReadAfter
  iexists R, s, sl, m
  iframe Hrev HR Hs Hsl Hps Hvals
  ipureintro
  have ha : ∀ v ∈ s, v.key = key → sint.Z r < sint.Z v.createRev := by
    intro v hv hk
    apply Classical.byContradiction
    intro hn
    have h := Int.not_lt.mp hn
    obtain ⟨w, hw, hwk, _⟩ := Hp v hv h hr
    exact Ha w hw (hwk.trans hk)
  refine ⟨hr, Hn, ha, ?_⟩
  intro hc
  cases s with
  | nil => simp at Hn; word
  | cons v s =>
    have h := hc v List.mem_cons_self
    exact False.elim (Int.not_lt.mpr h.2 (ha v List.mem_cons_self h.1))

end

variable [go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- Linearizable Get(ctx, key, WithPrefix()) after Wait or Release succeeded at r.
An error carries no observation of the prefix. -/
theorem wp_Get_after_barrier [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (api : Loc) (γ : KMNames) (key : GoString) (hp : key ≠ [])
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (sl : GoSlice) (r : w64) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      isKv api γ.kv false ∗ kmInv γ ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗
      optsAt sl [withPrefixM] ∗ etcdReached (EM := etcdModelOfKV γ) r ∗
      etcdAbsent (EM := etcdModelOfKV γ) key key r ∗ ⌜key.length ≤ recipesPfxMax⌝ }}
    (App (App (App (Val #(methods (kvIfaceOf api).ty go!"Get" (kvIfaceOf api).v))
      (Val #(GoInterface.ok ci))) (Val #key)) (Val #sl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ statusErrOk err ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ (⌜err = GoInterface.nil⌝ ∗
        barrierReadAfter (EM := etcdModelOfKV γ) key r resp)) }} := by
  iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hinv, #Hctx, #He, #Ho, #Hr, #Ha, %Hlen⟩ HΦ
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
  iapply barrierReadAfter_of_prefix (EM := etcdModelOfKV γ) key r resp $$ [$Ha $Hread]

end Perennial.EtcdGrove.recipes
