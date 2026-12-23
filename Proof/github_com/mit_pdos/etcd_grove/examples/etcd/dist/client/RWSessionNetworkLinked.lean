/- Start a session using WithContext and WithTTL on this same direct client.
Each successful start permits constructing mutexes for arbitrary prefixes. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RWMutexNetworkLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.SessionStartLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RecipeLease

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipes

open Iris Iris.BI Iris.ProofMode Net client etcd_dist etcd_dist_client etcdstart
open Perennial.EtcdGrove.concurrency go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.experimental.recipes.Assumptions]

omit [go_etcd_io.etcd.client.v3.experimental.recipes.Assumptions] in
theorem sessionOptions_pair (sl : GoSlice) (f g : GoFunc) (ctx : GoInterfaceOk) (ttl : w64) :
    sl ↦*□ [f, g] ∗ sessionOptSpec (GF := GF) f (withContextM (GoInterface.ok ctx)) ∗
      sessionOptSpec g (withTTLM ttl) ⊢
    sessOptsAt sl [withContextM (GoInterface.ok ctx), withTTLM ttl] := by
  unfold sessionOptSpec
  iintro ⟨#Hs, #Hf, #Hg⟩
  unfold sessOptsAt sessionOptSpec
  iexists [f, g]
  iframe Hs
  isplitl []
  · ipureintro; rfl
  iintro !> %i %a %b %ha %hb
  rcases i with _ | (_ | i)
  · cases ha; cases hb; iexact Hf
  · cases ha; cases hb; iexact Hg
  · simp at ha

variable [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.etcd.cache.v3.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

theorem rwmutex_session_network [π : NetProtoGS]
    (cl : Loc) (eps : List GoString) (t : GName) (V : WEnv GF)
    (Γ : DistView) (hauth : Γ.auth = false) (γ : KMNames) (hγ : γ.kv = Γ.kv)
    (hW : γ.W = recipeLog) (hl : Γ.kv.lm = .revocable) (hne : eps ≠ [])
    (hls : ∀ a b : w64, Γ.ls a = Γ.ls b → a = b)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (sl : GoSlice) (ttl : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
        levelTok 0 ∗ isNewClient cl eps (tableWEnv Γ eps t V) ∗ clientNoProxy cl ∗
        membersAt (Gg := hG.goose_globalGS) eps Γ ∗ auth.modeTag t auth.AuthMode.off ∗
        kmInv γ ∗ kmReachedAt γ (W64 1) ∗
        context.isContext ctx cd ∗ metadata.outgoingCtxOkC ctx ∗
        sessOptsAt sl [withContextM (GoInterface.ok ctx), withTTLM ttl] }}
      (App (App (Val (@! go_etcd_io.etcd.client.v3.concurrency.NewSession)) (Val #cl)) (Val #sl))
    {{ (s : Loc) (err : GoInterface), RET (PairV #s #err); levelTok 0 ∗
        (⌜s = null ∧ err ≠ GoInterface.nil⌝ ∨
          (⌜err = GoInterface.nil ∧ s ≠ null⌝ ∗ ∃ (sg : SessionNames) (id : w64),
            isSession (EM := etcdModelOfKV γ) s sg cl id ∗ ⌜id ≠ W64 0⌝ ∗
            □ ∀ pfx : GoString,
              {{ ⌜pfx.length ≤ recipesPfxMax⌝ }}
                (App (App (Val (@! go_etcd_io.etcd.client.v3.experimental.recipes.NewRWMutex))
                  (Val #s)) (Val #pfx))
              {{ (m : Loc), RET #m;
                  rwNetKey (EM := etcdModelOfKV γ) m (pfx ++ go!"/") none ∗
                  rwNetMethods (EM := etcdModelOfKV γ) m (pfx ++ go!"/") id }})) }} := by
  have hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty :=
    Or.inr (by go_type_set)
  have hl' : γ.kv.lm = .revocable := hγ ▸ hl
  iintro %Φ ⟨#Hpkg, Hlt, #Hcl, #Hnp, #Hm, #Ht, #Hinv, #H1, #Hctx, #Hmd, #Ho⟩ HΦ
  ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Pcon : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency $$ []
  · iPkgInit
  ihave #Pio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hkr : kvLeaseRight (GF := GF) Γ.kv $$ []
  · rw [← hγ]
    iapply recipeLeaseRight γ hW
    iexact Hinv
  ihave ⟨%cx, #Hstart⟩ := sessionStartClient_of_new cl eps (tableWEnv Γ eps t V) Γ hauth hl hls hAs
    $$ [$Pc $Pio $Pctx $Hcl $Hnp $Hm $Hkr]
  iapply (wp_newSession_kv γ cl cx sl [withContextM (GoInterface.ok ctx), withTTLM ttl] ctx cd)
    $$ [$Pcon $Hlt $Hstart $Ho $Hctx $Hmd]
  · ipureintro; simp [sessOptsFold, withTTLM, withContextM]
    split <;> rfl
  inext
  iintro %s %err ⟨Hlt, Hout⟩
  iapply HΦ
  iframe Hlt
  icases Hout with (%He | ⟨%Hok, %sg, %id, #Hs, %Hid⟩)
  · ileft; ipureintro; exact He
  iright
  isplitl []
  · ipureintro; exact Hok
  iexists sg, id
  iframe Hs
  isplitl []
  · ipureintro; exact Hid.1
  iintro !> %pfx %Ψ !> %hlen HΨ
  iapply (rwmutex_network cl eps t V Γ hauth γ hγ hW hl' hne s sg id pfx hlen)
    $$ [$Hpkg $Hcl $Hnp $Hm $Ht $Hinv $H1 $Hs] [HΨ]
  iexact HΨ

end Perennial.EtcdGrove.recipes
end
