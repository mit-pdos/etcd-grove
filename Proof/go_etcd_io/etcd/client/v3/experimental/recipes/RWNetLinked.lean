/- The real queue transaction, point watch and delete suffice to run RWMutex. -/
module
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.RWMutexMethodsLinked
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueuePutNewKV
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueWaitKeyEvents
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueWaitEvents

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipes

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.experimental.recipes go_etcd_io.etcd.api.v3
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [EM : EtcdModel GF]
variable [go.Semantics] [go_etcd_io.etcd.client.v3.experimental.recipes.Assumptions]

theorem wp_NewRWMutex_net : NewRWMutex.specRW (GF := GF) (hG := hG) :=
  NewRWMutex.wp_proofRW context.wp_TODO

theorem RWMutex.wp_RUnlock_net : RWMutex.RUnlock.specRW (GF := GF) (hG := hG) :=
  RWMutex.RUnlock.wp_proofRW (RemoteKV.Delete.wp_proofRW context.wp_TODO)

theorem RWMutex.wp_Unlock_net : RWMutex.Unlock.specRW (GF := GF) (hG := hG) :=
  RWMutex.Unlock.wp_proofRW (RemoteKV.Delete.wp_proofRW context.wp_TODO)

/-- After a successful RLock, a successful RUnlock establishes absence of
the reader key at a revision no earlier than the reader's hold revision. -/
theorem RWMutex.wp_RUnlock_release (m : Loc) (pfx : GoString) (id lo : w64) :
    {{ levelTok 0 ∗ rwNetResult (GF := GF) m pfx id .read lo GoInterface.nil }}
      (App (Val (m @!! go.GoType.PointerType RWMutex.ty @!! go!"RUnlock")) (Val #()))
    {{ (err : GoInterface), RET #err; levelTok 0 ∗
        ∃ (ek : Loc) (st : RemoteKVSt) (R : w64),
          rwNetKey m pfx (some (ek, { st with kv := GoInterface.nil })) ∗
          keyCreatedAt pfx st.key [] id st.rev ∗ rwHeldAt pfx .read st.key st.rev R ∗
          (⌜err ≠ GoInterface.nil⌝ ∨ ∃ r : w64,
            etcdReached r ∗ etcdAbsent pfx st.key r ∗ ⌜sint.Z R ≤ sint.Z r⌝) }} := by
  iintro %Φ ⟨Hlt, Hres⟩ HΦ
  iunfold rwNetResult at Hres
  icases Hres with (⟨-, %ek, %st, %R, Hkey, #Hcreate, #HR, #Hheld, %Hp⟩ | ⟨%Hne, -⟩)
  · iapply (RWMutex.wp_RUnlock_net m pfx ek st R) $$ [$Hlt $Hkey $HR]
    inext
    iintro %err ⟨Hlt, Hkey, Hout⟩
    iapply HΦ
    iframe Hlt
    iexists ek, st, R
    iframe Hkey Hcreate Hheld
    by_cases h : err = GoInterface.nil
    · subst h
      iright
      iunfold rwUnlockResult at Hout
      rcases hkv : st.kv with kv | _
      · isimp only [hkv] at Hout
        icases Hout with (%hne | ⟨-, Habs⟩)
        · exact absurd rfl hne
        · iexact Habs
      · exact absurd hkv Hp.2
    · ileft
      ipureintro; exact h
  · exact absurd rfl Hne

variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

omit [HasExt reflectExt] in
theorem wp_newUniqueEphemeralKey_net : newUniqueEphemeralKey.specRW (GF := GF) (hG := hG) :=
  newUniqueEphemeralKey.wp_proofRW (newUniqueEphemeralKV.wp_proofRW
    (newEphemeralKV.wp_proofRW concurrency.Session.wp_Client concurrency.Session.wp_Lease
      (newKV.wp_proofQueue (putNewKV.wp_proofQueue v3.wp_Version v3.wp_Compare v3.wp_WithLease
        v3.wp_OpPut context.wp_TODO))))

omit [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] in
theorem RWMutex.wp_waitOnLastRev_net : RWMutex.waitOnLastRev.specRW (GF := GF) (hG := hG) :=
  RWMutex.waitOnLastRev.wp_proofRW concurrency.Session.wp_Client v3.wp_WithLastRev
    RemoteKV.wp_Revision v3.wp_WithMaxModRev
    (WaitEvents.wp_proofQueue v3.wp_WithRev (waitEvents.wp_proofQueue v3.WatchResponse.wp_Err))

theorem RWMutex.wp_RLock_net : RWMutex.RLock.specRW (GF := GF) (hG := hG) :=
  RWMutex.RLock.wp_proofRW wp_newUniqueEphemeralKey_net RWMutex.wp_waitOnLastRev_net

theorem RWMutex.wp_Lock_net : RWMutex.Lock.specRW (GF := GF) (hG := hG) :=
  RWMutex.Lock.wp_proofRW wp_newUniqueEphemeralKey_net RWMutex.wp_waitOnLastRev_net

/-- The current myKey field is exclusive. All four methods can be called again
when that field and the caller's level token have been recovered. -/
def rwNetMethods (m : Loc) (pfx : GoString) (id : w64) : IProp GF :=
  iprop((□ ∀ (o : Option (Loc × RemoteKVSt)) (lo : w64),
    {{ levelTok 0 ∗ rwNetKey m pfx o ∗ etcdReached lo }}
      (App (Val (m @!! go.GoType.PointerType RWMutex.ty @!! go!"RLock")) (Val #()))
    {{ (err : GoInterface), RET #err; levelTok 0 ∗ rwNetResult m pfx id .read lo err }}) ∗
    (□ ∀ (ek : Loc) (st : RemoteKVSt) (lo : w64),
    {{ levelTok 0 ∗ rwNetKey m pfx (some (ek, st)) ∗ etcdReached lo }}
      (App (Val (m @!! go.GoType.PointerType RWMutex.ty @!! go!"RUnlock")) (Val #()))
    {{ (err : GoInterface), RET #err; levelTok 0 ∗
        rwNetKey m pfx (some (ek, { st with kv := GoInterface.nil })) ∗ rwUnlockResult pfx st lo err }}) ∗
    (□ ∀ (o : Option (Loc × RemoteKVSt)) (lo : w64),
    {{ levelTok 0 ∗ rwNetKey m pfx o ∗ etcdReached lo }}
      (App (Val (m @!! go.GoType.PointerType RWMutex.ty @!! go!"Lock")) (Val #()))
    {{ (err : GoInterface), RET #err; levelTok 0 ∗ rwNetResult m pfx id .write lo err }}) ∗
    (□ ∀ (ek : Loc) (st : RemoteKVSt) (lo : w64),
    {{ levelTok 0 ∗ rwNetKey m pfx (some (ek, st)) ∗ etcdReached lo }}
      (App (Val (m @!! go.GoType.PointerType RWMutex.ty @!! go!"Unlock")) (Val #()))
    {{ (err : GoInterface), RET #err; levelTok 0 ∗
        rwNetKey m pfx (some (ek, { st with kv := GoInterface.nil })) ∗ rwUnlockResult pfx st lo err }}))

instance rwNetMethods_persistent (m : Loc) (pfx : GoString) (id : w64) :
    Persistent (rwNetMethods (GF := GF) m pfx id) := by
  unfold rwNetMethods; infer_instance

theorem wp_NewRWMutex_methods (s : Loc) (sg : concurrency.SessionNames) (cl : Loc)
    (id : w64) (pfx : GoString) (hlen : pfx.length ≤ recipesPfxMax) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
         concurrency.isSession s sg cl id ∗ rwClient cl (pfx ++ go!"/") id }}
      (App (App (Val (@! go_etcd_io.etcd.client.v3.experimental.recipes.NewRWMutex)) (Val #s))
        (Val #pfx))
    {{ (m : Loc), RET #m; rwNetKey m (pfx ++ go!"/") none ∗ rwNetMethods m (pfx ++ go!"/") id }} := by
  iintro %Φ ⟨#Hpkg, #Hs, #Hc⟩ HΦ
  ihave #Hctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hcci := _root_.Perennial.context.isClosedchanInit_of_init $$ Hctx
  iapply (wp_NewRWMutex_net s sg cl id pfx) $$ [$Hpkg $Hs $Hc $Hcci]
  · ipureintro; exact hlen
  inext
  iintro %m ⟨#Hm, Hk⟩
  iapply HΦ
  iframe Hk
  unfold rwNetMethods
  isplitl []
  · iintro !> %o %lo %Ψ !> ⟨Hlt, Hk, #Hlo⟩ HΨ
    iapply (RWMutex.wp_RLock_net m s sg cl id _ o lo) $$ [$Hpkg $Hlt $Hm $Hk $Hlo] [HΨ]
    iexact HΨ
  isplitl []
  · iintro !> %ek %st %lo %Ψ !> ⟨Hlt, Hk, #Hlo⟩ HΨ
    iapply (RWMutex.wp_RUnlock_net m _ ek st lo) $$ [$Hlt $Hk $Hlo] [HΨ]
    iexact HΨ
  isplitl []
  · iintro !> %o %lo %Ψ !> ⟨Hlt, Hk, #Hlo⟩ HΨ
    iapply (RWMutex.wp_Lock_net m s sg cl id _ o lo) $$ [$Hpkg $Hlt $Hm $Hk $Hlo] [HΨ]
    iexact HΨ
  · iintro !> %ek %st %lo %Ψ !> ⟨Hlt, Hk, #Hlo⟩ HΨ
    iapply (RWMutex.wp_Unlock_net m _ ek st lo) $$ [$Hlt $Hk $Hlo] [HΨ]
    iexact HΨ

end Perennial.EtcdGrove.recipes
end
