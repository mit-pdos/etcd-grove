/- Check that the reader prefix is populated just after RLock. A grant can
expire at any time. The condition below excludes a tombstone for this
reader's key only until the revision of the check. -/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.CreationHistory
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RWMutexClearNetworkLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipes

open Iris Iris.BI Iris.ProofMode Net client etcd_dist mvcc txn
open go_etcd_io.etcd.cache.v3 (statusErrOk)

open _root_.Perennial.EtcdGrove.concurrency (same_create_until noKeyDelete)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

private theorem state_of_observation (γ : KMNames) (pfx : GoString) (r : w64)
    (s : List EtcdKv) (U : Log) (hr : (sint.Z r).toNat < U.length) :
    kmEtcdState (GF := GF) γ r pfx s ∗ kmLog γ U ⊢
      ⌜s = underPfx pfx (stateAt U (sint.Z r).toNat)⌝ := by
  unfold kmEtcdState
  iintro ⟨⟨%L, #HL, %Hst⟩, #HU⟩
  ihave %Hcmp := kmLog_two γ L U $$ [$HL $HU]
  ipureintro
  obtain ⟨T, hL, hU, -⟩ := Hcmp
  rw [Hst.2.2, ← stateAt_of_prefix hL (r := _) (by omega), ← stateAt_of_prefix hU hr]

/-- A successful Get exposes the real slice length. In any observed
history reaching its revision, the original key persists until it is deleted. -/
def readerPresence (γ : KMNames) (k : GoString) (h : w64) (resp : Loc) : IProp GF :=
  iprop(∃ (R : w64) (sl : GoSlice), getRespRev resp R ∗
    structFieldRef go_etcd_io.etcd.client.v3.GetResponse go!"Kvs" resp ↦□ sl ∗
    □ ∀ U : Log, kmLog γ U -∗
      ⌜(sint.Z R).toNat < U.length ∧ noKeyDelete k (sint.Z h).toNat (sint.Z R).toNat U⌝ -∗
      ⌜sl.len ≠ W64 0⌝)

theorem readerPresence_of_get (γ : KMNames) (pfx k : GoString) (id h A : w64) (resp : Loc) :
    keyCreatedAt (GF := GF) (EM := etcdModelOfKV γ) pfx k [] id h ∗
      rwHeldAt (EM := etcdModelOfKV γ) pfx .read k h A ∗
      prefixRead (EM := etcdModelOfKV γ) (readerPrefix pfx) A resp ⊢
      readerPresence γ k h resp := by
  unfold keyCreatedAt rwHeldAt prefixRead
  rw [etcdModelOfKV_etcdState]
  iintro ⟨⟨-, %s, #Hs, %Hcr⟩, ⟨%_, -, %Hheld⟩,
    %R, %t, %sl, %m, #Hrev, -, #Ht, #Hsl, -, -, %Hread⟩
  unfold readerPresence
  iexists R, sl
  iframe Hrev Hsl
  iintro !> %U #HU %Hquiet
  have hle : (sint.Z h).toNat ≤ (sint.Z R).toNat := by omega
  ihave %Hsu := state_of_observation γ pfx h s U (Nat.lt_of_le_of_lt hle Hquiet.1) $$ [$Hs $HU]
  ihave %Htu := state_of_observation γ (readerPrefix pfx) R t U Hquiet.1 $$ [$Ht $HU]
  ipureintro
  obtain ⟨v, hv, hk, -⟩ := Hcr.2.2
  rw [Hsu] at hv
  obtain ⟨w, hw, hwk, _⟩ := same_create_until k v.createRev U _ _ hle Hquiet.1
    ⟨v, (mem_underPfx.mp hv).1, hk, rfl⟩ Hquiet.2
  have hm : w ∈ t := by
    rw [Htu]
    exact mem_underPfx.mpr ⟨hw, by rw [hwk]; exact Hheld.1⟩
  have hn : 0 < t.length := List.length_pos_of_mem hm
  have hl := Hread.2
  intro he
  rw [he] at hl
  word

variable [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- Keep the successful RLock result for release. The separate persistent
facts support the writer and a linearizable prefix read before it starts. -/
theorem wp_RLock_reader_check [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [π : NetProtoGS]
    (cl : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView) (hauth : Γ.auth = false)
    (γ : KMNames) (hγ : γ.kv = Γ.kv) (pfx : GoString) (m : Loc) (rid lo : w64)
    (hlen : (readerPrefix pfx).length ≤ recipesPfxMax) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
      levelTok 0 ∗ isNewClient cl eps V ∗ clientNoProxy cl ∗
      membersAt (Gg := hG.goose_globalGS) eps Γ ∗ kmInv γ ∗
      etcdReached (EM := etcdModelOfKV γ) lo ∗
      rwNetKey (EM := etcdModelOfKV γ) m pfx none ∗
      rwNetMethods (EM := etcdModelOfKV γ) m pfx rid }}
    (App (Val (m @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.experimental.recipes.RWMutex.ty
      @!! go!"RLock")) (Val #()))
  {{ (err : GoInterface), RET #err; levelTok 0 ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ (⌜err = GoInterface.nil⌝ ∗
        rwNetResult (EM := etcdModelOfKV γ) m pfx rid .read lo GoInterface.nil ∗
        ∃ (k : GoString) (h A : w64) (kv : GoInterfaceOk),
          keyCreatedAt (EM := etcdModelOfKV γ) pfx k [] rid h ∗
          rwHeldAt (EM := etcdModelOfKV γ) pfx .read k h A ∗
          etcdReached (EM := etcdModelOfKV γ) A ∗ clientKVAddr cl ↦□ GoInterface.ok kv ∗
          □ ∀ (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (sl : GoSlice),
            {{ levelTok 0 ∗ context.isContext ci cd ∗ metadata.outgoingCtxOkC ci ∗
                optsAt sl [withPrefixM] }}
              (App (App (App (Val #(methods kv.ty go!"Get" kv.v))
                (Val #(GoInterface.ok ci))) (Val #(readerPrefix pfx))) (Val #sl))
            {{ (resp : Loc) (e : GoInterface), RET (PairV #resp #e); levelTok 0 ∗ statusErrOk e ∗
                (⌜e ≠ GoInterface.nil⌝ ∨ (⌜e = GoInterface.nil⌝ ∗
                  readerPresence γ k h resp)) }})) }} := by
  have hp : readerPrefix pfx ≠ [] := by simp [readerPrefix]
  have hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty :=
    Or.inr (by go_type_set)
  iintro %Φ ⟨#Hpkg, Hlt, #Hcl, #Hnp, #Hm, #Hinv, #Hlo, Hkey, #Hmethods⟩ HΦ
  ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #HallW := ctxErrClientAllW_of EtcdGrove.context.wp_ErrAny hAs $$ Pctx
  ihave #Hall : ctxErrClientAll (GF := GF) $$ []
  · rw [show ctxErrClientAll (GF := GF) = ctxErrClientAllW by rfl]
    iexact HallW
  ihave ⟨%api, #Hapi⟩ := kvClient_of_new cl eps V Γ $$ [$Hcl $Hnp $Hm]
  ihave #HK := isKv_of_kvClientAt cl api eps V Γ hauth $$ Hapi
  ihave #Hkv : isKv (GF := GF) api γ.kv false $$ []
  · rw [hγ]; iexact HK
  iunfold kvClientAt at Hapi
  icases Hapi with ⟨-, -, #Hfield, -⟩
  iunfold rwNetMethods at Hmethods
  icases Hmethods with ⟨#Hlock, -⟩
  iapply Hlock $$ %none %lo [$Hlt $Hkey $Hlo]
  inext
  iintro %err ⟨Hlt, Hres⟩
  iapply HΦ
  iframe Hlt
  by_cases he : err = GoInterface.nil
  · subst err
    iright
    isplitl []
    · ipureintro; rfl
    ihave ⟨Hres, %k, %h, %A, #Hcr, #Hheld, #HA⟩ :=
      rwNetResult_reader γ m pfx rid lo $$ Hres
    iframe Hres
    iexists k, h, A, kvIfaceOf api
    iframe Hcr Hheld HA Hfield
    iintro !> %ci %cd %sl %Ψ !> ⟨Hlt, #Hctx, #Hmd, #Ho⟩ HΨ
    ihave #Hok := ctxOk_of_isContext ci cd $$ [$Hctx $Hmd]
    iunfold ctxErrClientAll at Hall
    ihave #He := Hall $$ %ci %cd Hctx
    iapply (wp_Get_prefix api γ (readerPrefix pfx) hp ci cd sl A)
      $$ [$Pc $Hlt $Hkv $Hinv $Hok $He $Ho $HA]
    · ipureintro; exact hlen
    inext
    iintro %resp %e ⟨Hlt, Hse, Hread⟩
    iapply HΨ
    iframe Hlt Hse
    icases Hread with (%Hne | ⟨%Heq, Hread⟩)
    · ileft; ipureintro; exact Hne
    iright
    isplitl []
    · ipureintro; exact Heq
    iapply readerPresence_of_get γ pfx k rid h A resp $$ [$Hcr $Hheld $Hread]
  · ileft; ipureintro; exact he

end Perennial.EtcdGrove.recipes
end
