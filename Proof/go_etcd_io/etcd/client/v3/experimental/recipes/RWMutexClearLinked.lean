/- The prefix check after a writer acquired the mutex. A nonempty successful
response witnesses a later reader put. Other keys and deletes are unrestricted. -/
module
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.RWMutexObserved
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.PrefixClearLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipes

open Iris Iris.BI Iris.ProofMode mvcc txn client
open go_etcd_io.etcd.cache.v3 (statusErrOk)

/-- A put to any key below the reader prefix after the initial reader's
creation and through the check. Earlier rounds can use different reader keys. -/
def readerPutBetween (pfx : GoString) (h R : w64) (L : Log) : Prop :=
  ∃ (i : Nat) (cs : List Change) (k val : GoString) (l : w64),
    sint.nat h < i ∧ i ≤ sint.nat R ∧ L[i]? = some cs ∧
      Change.put k val l ∈ cs ∧ readerPrefix pfx <+: k

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- The actual Kvs slice, its revision and the log justifying the check.
The conclusion about length needs no assumptions about how readers release. -/
def readerReadAfter (γ : KMNames) (pfx : GoString) (h B : w64) (resp : Loc) : IProp GF :=
  iprop(∃ (R : w64) (s : List EtcdKv) (sl : GoSlice) (m : KvMap) (L : Log),
    getRespRev resp R ∗ etcdReached (EM := etcdModelOfKV γ) R ∗ kmLog γ L ∗
    structFieldRef go_etcd_io.etcd.client.v3.GetResponse go!"Kvs" resp ↦□ sl ∗
    sl ↦*□ (m.map Prod.snd) ∗ kvValsAt m s ∗
    ⌜sint.Z B ≤ sint.Z R ∧ sint.Z sl.len = s.length ∧
      (sint.Z R).toNat < L.length ∧ s = underPfx (readerPrefix pfx) (stateAt L (sint.Z R).toNat) ∧
      (sl.len = W64 0 ∨ readerPutBetween pfx h R L)⌝)

theorem readerReadAfter_of_prefix (γ : KMNames) (pfx wkey : GoString)
    (h c B : w64) (resp : Loc) (hh : 0 < sint.Z h) (hlt : sint.Z h < sint.Z c) :
    rwHeldAt (GF := GF) (EM := etcdModelOfKV γ) pfx .write wkey c B ∗
      prefixRead (EM := etcdModelOfKV γ) (readerPrefix pfx) B resp ⊢
      readerReadAfter γ pfx h B resp := by
  unfold prefixRead
  rw [etcdModelOfKV_etcdState]
  iintro ⟨#Hw, %R, %s, %sl, %m, #Hrev, #HR, #Hs, #Hsl, #Hps, #Hvals, %Hread⟩
  ihave %Hmod := reader_mod_after_writer γ pfx wkey c B R s Hread.1 $$ [$Hw $Hs]
  ihave %Hbounds := kmEtcdState_revs γ R (readerPrefix pfx) s $$ Hs
  ihave ⟨%L, #HL, %Hlog⟩ := kmEtcdState_elim γ R (readerPrefix pfx) s $$ Hs
  ihave %Hlen : ⌜L.length < 2 ^ 63⌝ $$ []
  · iunfold kmLog at HL
    icases HL with ⟨%_, -, %hL⟩
    ipureintro; exact hL.2.2.1
  unfold readerReadAfter
  iexists R, s, sl, m, L
  iframe Hrev HR HL Hsl Hps Hvals
  ipureintro
  have hj : (sint.Z R).toNat < L.length := by omega
  refine ⟨Hread.1, Hread.2, hj, Hlog.2.2, ?_⟩
  cases s with
  | nil =>
    left
    have hzero := Hread.2
    simp only [List.length_nil] at hzero
    word
  | cons v s =>
    right
    have hv : v ∈ v :: s := List.mem_cons_self
    have hvm := Hmod v hv
    have hvr := (Hbounds v hv).2.2.1
    rw [Hlog.2.2] at hv
    obtain ⟨hstate, hpfx⟩ := mem_underPfx.mp hv
    obtain ⟨cs, val, l, hi, hp⟩ := mod_put L Hlen _ hj v hstate
    exact ⟨uint.nat v.modRev, cs, v.key, val, l, by word, by word, hi, hp, hpfx⟩

/-- Compare the check's log with any observed history U that reaches its
revision. No put to read/ between h and R implies the actual response slice
has length zero. U can include later rounds and arbitrary unrelated writes. -/
theorem readerReadAfter_clear (γ : KMNames) (pfx : GoString) (h B : w64) (resp : Loc) :
    readerReadAfter (GF := GF) γ pfx h B resp ⊢
      ∃ (R : w64) (sl : GoSlice),
        getRespRev resp R ∗ structFieldRef go_etcd_io.etcd.client.v3.GetResponse go!"Kvs" resp ↦□ sl ∗
        □ ∀ U : Log, kmLog γ U -∗
          ⌜sint.nat R < U.length ∧ ¬ readerPutBetween pfx h R U⌝ -∗
          ⌜sl.len = W64 0⌝ := by
  unfold readerReadAfter
  iintro ⟨%R, %s, %sl, %m, %L, #Hr, -, #HL, #Hsl, -, -, %Hread⟩
  iexists R, sl
  iframe Hr Hsl
  iintro !> %U #HU %Hquiet
  ihave %Hcmp := kmLog_two γ L U $$ [$HL $HU]
  ipureintro
  rcases Hread.2.2.2.2 with hz | ⟨i, cs, k, val, l, hlo, hhi, hcs, hput, hk⟩
  · exact hz
  exfalso
  apply Hquiet.2
  refine ⟨i, cs, k, val, l, hlo, hhi, ?_, hput, hk⟩
  obtain ⟨T, hL, hU, -⟩ := Hcmp
  have hT : T[i]? = some cs := by
    obtain ⟨xs, rfl⟩ := hL
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hcs).choose]
    exact hcs
  obtain ⟨ys, rfl⟩ := hU
  rw [List.getElem?_append_left (Nat.lt_of_le_of_lt hhi Hquiet.1)] at hT
  exact hT

variable [go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem wp_Get_after_writer [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (api : Loc) (γ : KMNames) (hW : γ.W = recipeLog)
    (pfx rkey wkey : GoString) (rid wid h c A B : w64) (hle : sint.Z A ≤ sint.Z c)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (sl : GoSlice) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      isKv api γ.kv false ∗ kmInv γ ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗
      optsAt sl [withPrefixM] ∗ etcdReached (EM := etcdModelOfKV γ) B ∗
      keyCreatedAt (EM := etcdModelOfKV γ) pfx rkey [] rid h ∗
      rwHeldAt (EM := etcdModelOfKV γ) pfx .read rkey h A ∗
      keyCreatedAt (EM := etcdModelOfKV γ) pfx wkey [] wid c ∗
      rwHeldAt (EM := etcdModelOfKV γ) pfx .write wkey c B ∗
      ⌜(readerPrefix pfx).length ≤ recipesPfxMax⌝ }}
    (App (App (App (Val #(methods (kvIfaceOf api).ty go!"Get" (kvIfaceOf api).v))
      (Val #(GoInterface.ok ci))) (Val #(readerPrefix pfx))) (Val #sl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ statusErrOk err ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ (⌜err = GoInterface.nil⌝ ∗ readerReadAfter γ pfx h B resp)) }} := by
  have hp : readerPrefix pfx ≠ [] := by simp [readerPrefix]
  iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hinv, #Hctx, #He, #Ho, #HB, #Hr, #Hra, #Hw, #Hwb, %Hlen⟩ HΦ
  iapply fupd_wp
  imod reader_before_writer γ hW pfx rkey wkey rid wid h c A B hle
    $$ [$Hinv $Hr $Hra $Hw $Hwb] with %Hhc
  imodintro
  iapply (wp_Get_prefix api γ (readerPrefix pfx) hp ci cd sl B)
    $$ [$Pc $Hlt $Hkv $Hinv $Hctx $He $Ho $HB]
  · ipureintro; exact Hlen
  inext
  iintro %resp %err ⟨Hlt, Hse, Hres⟩
  iapply HΦ
  iframe Hlt Hse
  icases Hres with (%Hne | ⟨%Heq, Hread⟩)
  · ileft; ipureintro; exact Hne
  iright
  isplitl []
  · ipureintro; exact Heq
  iapply readerReadAfter_of_prefix γ pfx wkey h c B resp Hhc.1 Hhc.2 $$ [$Hwb $Hread]

end Perennial.EtcdGrove.recipes
end
