/-
Lean-first (no Rocq counterpart).

`RunStore`'s proof (`Spec/.../k8s/dist/RunStore.lean`; k8s-dist K8-35): the seeds through a client of `eps`
(`SeedShared`), the API servers' wait, the cache and lintest's clients (`RunLin2.specChk` with `AcceptAll`'s
model as the checker's, the store's semantic model `pMF g0 decOp` as the clients'), then the checks.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.RunStore
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.CheckShared
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.ended
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.itoa
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.SetFeatures
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AwaitAccept
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.NewClients
public import Spec.go_etcd_io.etcd.client.v3.Client__Close
public import Spec.go_uber_org.zap.NewNop
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Seeded__NewCache
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Gen
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Record
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.PastRead
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.PinnedRead
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.AcceptAll
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.HistoryRevs
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.lintest.RunLin2Chk
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.lintest.CounterClock
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.LeaseDefs

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net k8s client etcd_dist k8s_etcd3
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

instance storeDoOk_persistent (c : StoreCfg GF DObj) (g0 : HSt) (libState : linkv.PSet HSt Input → IProp GF)
    (E : CoPset) (addrsL : List GoString) (cd : github_com.mit_pdos.etcd_grove.examples.lib.remote.Codec) :
    Persistent (storeDoOk c g0 libState E addrsL cd) := by
  unfold storeDoOk; infer_instance

/-- `clientCoreAt_of_new` (`etcd/dist/client/LeaseDefs.lean`) without its `v3rpc.Assumptions`, which its
proof does not use and `RunStore.spec` does not take. -/
theorem clientCoreAt_of_new' (cl : Loc) (eps : List GoString) (V : WEnv GF) :
    isNewClient cl eps V ∗ clientNoProxy cl ⊢ clientCoreAt cl := by
  iintro ⟨#Hnc, #Hnp⟩
  iunfold isNewClient at Hnc
  icases Hnc with ⟨#Hkv, #Hrc, -⟩
  iunfold clientKVAt at Hkv
  icases Hkv with ⟨%Hnn, %conn, %sl, #Hconn, -, #Hco, -⟩
  iunfold retryClientOk at Hrc
  icases Hrc with ⟨-, #Hlg, -⟩
  iunfold clientNoProxy at Hnp
  icases Hnp with ⟨%cfg, %n, -, #Hcfg, -⟩
  iunfold clientCoreAt
  iframe Hlg
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · iexists conn; iexact Hconn
  isplitr
  · iexists sl; iexact Hco
  iexists cfg; iexact Hcfg

theorem RunStore.wp_proof
    (wp_SetFeatures : SetFeatures.spec (GF := GF) (hG := hG))
    (wp_NewNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (wp_NewClients : etcdstart.NewClients.spec (GF := GF) (hG := hG))
    (wp_Close : EtcdGrove.Client.Close.spec (GF := GF) (hG := hG))
    (wp_SeedShared : SeedShared.spec (GF := GF) (hG := hG))
    (wp_AwaitAccept : etcd_dist_client.AwaitAccept.spec (GF := GF) (hG := hG))
    (wp_NewCache : Seeded.NewCache.spec (GF := GF) (hG := hG))
    (wp_Gen : Gen.spec (GF := GF) (hG := hG))
    (wp_Record : Record.spec (GF := GF) (hG := hG))
    (wp_PastRead : PastRead.spec (GF := GF) (hG := hG))
    (wp_PinnedRead : PinnedRead.spec (GF := GF) (hG := hG))
    (wp_AcceptAll : AcceptAll.spec (GF := GF) (hG := hG))
    (wp_CounterClock : lintest.CounterClock.spec (GF := GF) (hG := hG))
    (wp_Run : lintest.RunLin2.specChk (GF := GF) (hG := hG))
    (wp_HistoryRevs : HistoryRevs.spec (GF := GF) (hG := hG))
    (wp_ended : ended.spec (GF := GF) (hG := hG))
    (wp_itoa : itoa.spec (GF := GF) (hG := hG)) :
    RunStore.spec (GF := GF) (hG := hG) := by
  intro _ _ w eps addrs epsL addrsL obs Γ c Q E hAs hV hauth htb hrb hpl hE hC hW hO hWO h31 hlen h60
  wp_start as ⟨Hcc, Hlt, #Heps, #Haddrs, #Hms, #Hap, Hseeds, Hcontract, Hobs⟩
  ihave #P3 : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 $$ []
  · iPkgInit
  ihave #Pes : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Pdc : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client $$ []
  · iPkgInit
  ihave #Plt : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_SetFeatures as %bf -
  (try wp_auto)
  cases bf
  · wp_auto
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  wp_auto
  wp_apply wp_NewNop as %lg Hlg
  wp_apply (wp_NewClients eps epsL lg (Classical.choice hV) htb hpl) $$ [$Hlt $Hlg] as %cl %cerr ⟨Hlt, Hcl⟩
  · iframe #
  icases Hcl with (⟨%Hcerr, #Hnc, -, #Hnp, -⟩ | %Hcfail)
  rotate_left
  · obtain ⟨Hcerr, -⟩ := Hcfail
    cases cerr with
    | nil => exact absurd rfl Hcerr
    | ok ei => ?_
    wp_auto
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst Hcerr
  ihave #Hcore := clientCoreAt_of_new' cl epsL (Classical.choice hV) $$ [Hnc Hnp]
  · iframe #
  ihave ⟨%api, #Hkvc⟩ := kvClient_of_new cl epsL (Classical.choice hV) Γ $$ [Hnc Hnp Hms]
  · iframe #
  wp_auto
  wp_apply (wp_SeedShared cl api epsL (Classical.choice hV) Γ Q hAs hauth) $$ [$Hlt $Hseeds] as %sd %ok ⟨Hlt, Hsd⟩
  · iframe #
  (try wp_auto)
  wp_apply wp_Close as %ce -
  · iframe #
  (try wp_auto)
  icases Hsd with (%Hok | ⟨%Hok, %r1, %r2, %σ1, %σ2, HQ1, HQ2, %Hr, #Hst0, %hs, Hh0, Hhs⟩)
  · subst Hok
    wp_auto
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst Hok
  wp_auto
  wp_apply wp_AwaitAccept addrs addrsL as %up -
  · iframe #
  (try wp_auto)
  cases up
  · wp_auto
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  obtain ⟨hr1, hr2, hr1g, hr12, -⟩ := Hr
  have hpre : uint.nat r1 = σ1.rev + 1 ∧ uint.nat r2 = σ2.rev + 1 ∧ 1 < uint.nat r1 ∧ uint.nat r1 < uint.nat r2 :=
    ⟨hr1, hr2, hr1g, hr12⟩
  imod Hcontract $$ %r1 %r2 %σ1 %σ2 HQ1 HQ2 %hpre with ⟨%Hrb, %libState, Hlib, #Hcodec⟩
  obtain ⟨Hwf, -, Hg0rv, -⟩ := seedSharedL_ok r1 r2 hr1g hr12
  ihave %Hs0rv : ⌜sd.st0'.rv' = (seedSharedL r1 r2).st.rv⌝ $$ [Hst0]
  · iunfold storeOwn at Hst0; icases Hst0 with ⟨-, %h⟩; ipureintro; exact h
  have hf62 : uint.Z sd.st0'.rv' < 2 ^ 62 := by
    rw [Hs0rv, Hg0rv]; have : uint.nat r2 < 2 ^ 61 := Hrb; word
  iunfold storeObsOk at Hobs
  icases Hobs with ⟨#Hready, Hhist⟩
  wp_auto
  wp_bind (App (Val _) (Val _))
  iapply Hready
  · ipureintro; trivial
  inext
  iintro -
  wp_auto
  wp_method_call
  (try wp_auto)
  wp_apply wp_NewCache c storeRevBound sd w.Clients' w.Ops' hf62 as %tbl ⟨#Htbl, #Hfl⟩
  (try wp_auto)
  wp_bind (App (Val _) (Val _))
  iapply Hcodec
  · ipureintro; trivial
  inext
  iintro %cd #Hdo
  wp_auto
  wp_apply wp_AcceptAll as %m ⟨%Hp, #Hinit, %Hsc, #Hstep, #Heh⟩
  -- WIP (K8-35): `CounterClock`, then `RunLin2.specChk` with `S` = `pMF g0 decOp` (ioOk: `k8setcd3S g0`'s and
  -- `OutRevsBelow`, later `InRevsBelow`) and `Sc` = `acceptS`; blocked: the `apply` closure's `addrs[in.Client]`
  -- needs `in.Client < len(addrs)`, which `lintest.genSpec` does not give (handoff K8-35, B1)
  sorry

end proof

end k8s_dist
end EtcdGrove
end Perennial
