/-
Proof of `Spec/go_etcd_io/etcd/client/v3/Client__dial.lean` (item 5, client construction).
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.Client__dial
public import Spec.go_etcd_io.etcd.client.v3.Client__dialSetupOpts
public import Spec.go_etcd_io.etcd.client.v3.authority
public import Spec.google_golang_org.grpc.NewClient
public import Proof.google_golang_org.grpc.ParseTargetEtcd
public import Spec.fmt.SprintfArgs
public import Proof.fmt.SprintfPure
public import Spec.google_golang_org.grpc.WithPerRPCCredentials
public import Spec.go_etcd_io.etcd.client.v3.credentials.perRPCCredentialBundle__PerRPCCredentials

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- The lowercase hexadecimal digits are host bytes `url.Parse` accepts (#81 group D, 2026-12-03:
etcd's target's host, `0x` and the digits). -/
private theorem hexNat_hostByteOk (n : Nat) :
    ∀ b ∈ _root_.Perennial.fmt.hexNat n, grpcHostByteOk b := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    have hd : grpcHostByteOk (_root_.Perennial.fmt.hexDigitByte (n % 16)) := by
      have h16 : n % 16 < 16 := Nat.mod_lt _ (by decide)
      generalize n % 16 = d at h16
      unfold _root_.Perennial.fmt.hexDigitByte grpcHostByteOk
      have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨
          d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;> decide
    intro b hb
    rw [_root_.Perennial.fmt.hexNat_eq] at hb
    split at hb
    · simp at hb; subst hb; exact hd
    · rcases List.mem_append.1 hb with h | h
      · exact ih (n / 16) (by omega) b h
      · simp at h; subst h; exact hd

/-- **etcd's dial target `etcd-endpoints://0x<hex>/a` has a host `url.Parse` accepts** (#81 group D,
2026-12-03, `dialTargetOk`'s resolver arm). -/
private theorem etcdTarget_hostOk (a : GoString) (z : Int) (hz : 0 ≤ z) :
    ∃ h : GoString, h ≠ [] ∧ (∀ b ∈ h, grpcHostByteOk b) ∧
      go!"etcd-endpoints" ++ (go!"://0x" ++ (_root_.Perennial.fmt.hexPad 0 z ++ (go!"/" ++ (a ++ [])))) =
        go!"etcd-endpoints" ++ go!"://" ++ h ++ go!"/" ++ a := by
  refine ⟨go!"0x" ++ _root_.Perennial.fmt.hexPad 0 z, by simp, ?_, ?_⟩
  · intro b hb
    unfold _root_.Perennial.fmt.hexPad _root_.Perennial.fmt.padZeros at hb
    rw [if_neg (by omega)] at hb
    simp only [Nat.zero_sub, List.replicate_zero, List.nil_append] at hb
    rcases List.mem_append.1 hb with h | h
    · simp at h; rcases h with rfl | rfl <;> (unfold grpcHostByteOk; decide)
    · exact hexNat_hostByteOk _ b h
  · simp

theorem Client.dial.wp_proof
    (wp_dialSetupOpts : Client.dialSetupOpts.spec (GF := GF) (hG := hG))
    (wp_authority : authority.spec (GF := GF) (hG := hG))
    (wp_NewClient : grpc.NewClient.spec (GF := GF) (hG := hG))
    (wp_Sprintf : fmt.SprintfArgs.spec (GF := GF) (hG := hG))
    (wp_PerRPCCredentials :
      credentials.perRPCCredentialBundle.PerRPCCredentials.spec (GF := GF) (hG := hG))
    (wp_WithPerRPCCredentials : grpc.WithPerRPCCredentials.spec (GF := GF) (hG := hG)) :
    Client.dial.spec (GF := GF) (hG := hG) := by
  intro c cfg cr sl rb esl eps atb P n
  wp_start as ⟨Hlt, #Hc, #Hcfg, #Hdo, #Hdir, #Hatb, #Htb, #Heps, #Hesl, %Hplain, #Hds, Hrb, %Hcr0⟩
  ihave #Htracing := retryClientOk_tracingOff c $$ Hc
  -- (2026-11-24, `notes/putget-dist-plan.md` §12) the caller's options, `WithNoProxy()`'s
  iunfold noProxyOptsAt, dialOptsAt at Hdo
  icases Hdo with ⟨%osu, #Hdo, #Hdod⟩
  ihave %Hlu := (BigSepL2.bigSepL2_length (Φ := fun _ o d => grpcDialOptIs (GF := GF) o d)
    (l1 := osu) (l2 := List.replicate n GrpcDialOpt.noProxy)) $$ Hdod
  obtain ⟨ep, rest, rfl⟩ : ∃ ep rest, eps = ep :: rest := by
    cases eps with
    | nil => exact absurd rfl Hplain.1
    | cons a l => exact ⟨a, l, rfl⟩
  have Hp1 : plainEndpoint ep := Hplain.2 ep List.mem_cons_self
  ihave #Hgrpc : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc $$ []
  · iPkgInit
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_dialSetupOpts c cfg cr sl [.resolvers [rb]] $$ [$Hc $Hcfg $Hds]
    as %o1 ⟨%si, %ic, %tc, %Htc, #Ho1, Ho1c, #Hsi, #Hic⟩
  -- (2026-12-02, `notes/axiom-review/grpc-creds-peer.md`) the transport credentials are grpc's insecure ones
  have Htci : insecureCredsIs tc := by
    by_cases hn : cr = GoInterface.nil
    · exact Htc.1 hn
    · rw [Htc.2 hn]; exact Hcr0.resolve_left hn
  iunfold dialOptsAt at Ho1
  icases Ho1 with ⟨%os1, #Hos1, #Hos1d⟩
  iStructNamed Hcfg
  -- (2026-10-25, the auth plan's E2d) the token bundle, if any, as per-RPC credentials
  wp_join iprop(∃ (o1' : GoSlice) (ex : List GrpcDialOpt) (os1' : List GoInterface),
      c_ptr ↦ c ∗ opts_ptr ↦ o1' ∗ o1' ↦*□ os1' ∗ ownSliceCap GoInterface o1' (DFrac.own 1) ∗
      ([∗list] o;d ∈ os1';(kaOpts cfg ++ [GrpcDialOpt.resolvers [rb]] ++
          [GrpcDialOpt.transportCreds tc, GrpcDialOpt.streamInterceptor si,
            GrpcDialOpt.unaryInterceptor ic] ++ ex), grpcDialOptIs o d) ∗
      (⌜ex = []⌝ ∨ ∃ pc, ⌜ex = [GrpcDialOpt.perRPCCreds pc] ∧ atb ≠ GoInterface.nil⌝ ∗ perRPCCredsOk pc clientRes (tokMdOk P)))
    at next with [c opts Ho1c] as ⟨%o1', %ex, %os1', c, opts, #Hos1', Ho1c', #Hex, #Hexc⟩
  · icases Htb with (%Hnil | #Hb)
    · subst Hnil
      wp_auto
      wp_join_done
      iexists o1, [], os1
      iframe c opts Hos1 Ho1c
      isplitr
      · rw [List.append_nil]; iexact Hos1d
      · ileft; ipureintro; rfl
    iunfold tokenBundleInv at Hb
    icases Hb with ⟨%b, %rc, %Hbeq, #Hrc, #Hinv⟩
    subst Hbeq
    wp_auto
    wp_apply wp_PerRPCCredentials b rc P $$ [$Hrc $Hinv] as %pc #Hpc
    wp_apply wp_WithPerRPCCredentials pc $$ [$Hgrpc] as %o #Ho
    wp_apply wp_slice_literal (V := GoInterface) [o]
    isplitr
    · ipureintro; rfl
    iintro %ol ⟨Hol, -⟩
    (try wp_auto)
    wp_apply wp_slice_append_dfrac (V := GoInterface) o1 os1 DFrac.discard _ [o] (DFrac.own 1)
      $$ [$Hos1 $Ho1c $Hol] as %o1' ⟨#Ho1', Ho1c', -⟩
    · ipureintro; exact DFrac.valid_discard
    (try wp_auto)
    wp_join_done
    iexists o1', [GrpcDialOpt.perRPCCreds pc], os1 ++ [o]
    iframe c opts Ho1' Ho1c'
    isplitr
    · iapply (BigSepL2.bigSepL2_append (l1b := [o]) (l2b := [GrpcDialOpt.perRPCCreds pc])
        (Or.inr rfl)).2
      isplitl []
      · iexact Hos1d
      · iapply BigSepL2.bigSepL2_singleton.2; iexact Ho
    · iright
      iexists pc
      iframe Hpc
      ipureintro; exact ⟨rfl, by simp⟩
  wp_apply wp_slice_append_dfrac (V := GoInterface) o1' os1' DFrac.discard cfg.DialOptions' osu
    DFrac.discard $$ [$Hos1' $Ho1c' $Hdo] as %o2 ⟨#Ho2, Ho2c, -⟩
  · ipureintro; exact DFrac.valid_discard
  -- the dial's options: etcd's, then the caller's (`WithNoProxy()`'s)
  ihave #Hdo2 : dialOptsAt (GF := GF) o2 (kaOpts cfg ++ [GrpcDialOpt.resolvers [rb]] ++
      [GrpcDialOpt.transportCreds tc, GrpcDialOpt.streamInterceptor si,
        GrpcDialOpt.unaryInterceptor ic] ++ ex ++ List.replicate n GrpcDialOpt.noProxy) $$ []
  · iunfold dialOptsAt
    iexists os1' ++ osu
    iframe Ho2
    iapply (BigSepL2.bigSepL2_append (l1b := osu) (l2b := List.replicate n GrpcDialOpt.noProxy)
      (Or.inr Hlu)).2
    isplitl []
    · iexact Hex
    · iexact Hdod
  -- `clientTargetSeq.Add(1)`: the target's number (any value), under the counter's invariant
  ihave Hci : (go_etcd_io.etcd.cache.v3.clientv3Init : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hci with ⟨-, -, -, -, -, -, -, -, #Hcts⟩
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  wp_apply _root_.Perennial.sync.atomic.Uint64.wp_Add _ (W64 1) $$ [$Hat]
  iinv Hcts with ⟨%k, >Hn⟩ Hclose
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑go_etcd_io.etcd.cache.v3.clientTargetSeqN from
    Std.LawfulSet.empty_subset)
  iintro Hmask
  inext
  iexists k
  iframe Hn
  iintro Hn
  imod Hmask with -
  imod Hclose $$ [Hn] with -
  · inext; iexists _; iexact Hn
  imodintro
  (try wp_auto)
  ihave %Hlen := ownSlice_len _ _ _ $$ Hesl
  rw [ite_eq_left (by simp at Hlen; word)]
  wp_apply wp_load_slice_index esl (sint.Z (W64 0)) (ep :: rest) DFrac.discard ep (by decide) $$ [$Hesl]
    as -
  · ipureintro; rfl
  wp_apply wp_authority ep as %a %Ha
  · ipureintro; exact Hp1
  wp_apply wp_slice_literal (V := GoInterface)
    [interface.mkOk go.string #(go!"etcd-endpoints"),
      interface.mkOk go.uint64 #(k + W64 1), interface.mkOk go.string #a]
  isplitr
  · ipureintro; rfl
  iintro %al ⟨Hal, -⟩
  (try wp_auto)
  -- `Sprintf("%s://0x%x/%s", resolver.Schema, n, a)`: the scheme, then `://`
  wp_apply (fmt.wp_Sprintf_pure wp_Sprintf go!"%s://0x%x/%s"
    [.dir none _root_.Perennial.fmt.verb_s, .lit go!"://0x", .dir none _root_.Perennial.fmt.verb_x,
      .lit go!"/", .dir none _root_.Perennial.fmt.verb_s] _ _ _ (DFrac.own 1) (by fmt_encode)
    (by fmt_fits) (.str _ _ _ (.int _ _ _ _ (.uint64 _) (.str _ _ _ .nil)))) $$ [$Hal] as %tgt ⟨-, %Hout⟩
  have Hhost : ∃ h : GoString, h ≠ [] ∧ (∀ b ∈ h, grpcHostByteOk b) ∧
      tgt = go!"etcd-endpoints" ++ go!"://" ++ h ++ go!"/" ++ a := by
    rw [Hout]
    simp (config := { decide := true }) only [_root_.Perennial.fmt.dirOutFn,
      _root_.Perennial.fmt.render, ite_true, ite_false]
    exact etcdTarget_hostOk _ _ (by word)
  obtain ⟨host, Hne, Hhost, Htgt⟩ := Hhost
  have Hpre : grpcTargetHostOk go!"etcd-endpoints" tgt := ⟨host, a, Hne, Hhost, Htgt⟩
  -- (#102, 2026-12-25) no proxy: a `WithNoProxy()`, the first endpoint a loopback literal, or the environment
  ihave #HdirG : ∀ ex' : List GrpcDialOpt, grpcDialDirect (GF := GF) (ex' ++ List.replicate n .noProxy) tgt $$ []
  · iintro %ex'
    iunfold clientDirect at Hdir
    iunfold grpcDialDirect
    icases Hdir with (%Hn | %Hl | #He)
    · ileft; ipureintro
      exact List.mem_append_right _ (List.mem_replicate.2 ⟨by omega, rfl⟩)
    · iright; ileft; ipureintro
      obtain ⟨ep', he, hl⟩ := Hl
      simp only [List.head?_cons, Option.some.injEq] at he
      subst he
      exact ⟨a, by rw [Ha]; exact hl, Or.inr ⟨_, host, by unfold grpcSchemeOk; decide, Hhost, Htgt⟩⟩
    · iright; iright; iexact He
  have Hdok0 : dialOk ([GrpcDialOpt.resolvers [rb]] ++
      [.transportCreds tc, .streamInterceptor si, .unaryInterceptor ic]) rb := by
    refine ⟨?_, by simp⟩
    intro rbs h
    simp at h
    exact h
  -- (2026-10-21, D28) the keepalive option, if any, first
  have Hdok1 : dialOk (kaOpts cfg ++ [GrpcDialOpt.resolvers [rb]] ++
      [.transportCreds tc, .streamInterceptor si, .unaryInterceptor ic]) rb := by
    rw [List.append_assoc]; exact dialOk_kaOpts cfg _ rb Hdok0
  -- (E2d) the per-RPC credentials, if any, last
  -- (C1) the credentials, if any, are the dial's only ones
  have Hcr : credsOfDial (kaOpts cfg ++ [GrpcDialOpt.resolvers [rb]] ++
      [.transportCreds tc, .streamInterceptor si, .unaryInterceptor ic] ++ ex) = credsOfDial ex := by
    rw [credsOfDial_append, credsOfDial_append, credsOfDial_append]
    unfold kaOpts
    split <;> simp [GrpcDialOpt.credsOf]
  -- (2026-11-24) the caller's `WithNoProxy()`'s add none
  have Hcr' : credsOfDial (kaOpts cfg ++ [GrpcDialOpt.resolvers [rb]] ++
      [.transportCreds tc, .streamInterceptor si, .unaryInterceptor ic] ++ ex ++
      List.replicate n .noProxy) = credsOfDial ex := by
    rw [credsOfDial_append, credsOfDial_noProxy, List.append_nil]; exact Hcr
  -- (2026-12-02) the dial's credentials are insecure: the last option setting them is `tc`'s
  have Hci : ∀ ex' : List GrpcDialOpt, ex'.filterMap GrpcDialOpt.credsSetOf = [] →
      dialCredsInsecure (kaOpts cfg ++ [GrpcDialOpt.resolvers [rb]] ++
        [.transportCreds tc, .streamInterceptor si, .unaryInterceptor ic] ++ ex' ++
        List.replicate n .noProxy) := by
    intro ex' hex
    have e : kaOpts cfg ++ [GrpcDialOpt.resolvers [rb]] ++
        [GrpcDialOpt.transportCreds tc, .streamInterceptor si, .unaryInterceptor ic] ++ ex' ++
        List.replicate n .noProxy = (kaOpts cfg ++ [GrpcDialOpt.resolvers [rb]]) ++
        GrpcDialOpt.transportCreds tc :: ([GrpcDialOpt.streamInterceptor si, .unaryInterceptor ic] ++
          ex' ++ List.replicate n .noProxy) := by simp
    rw [e]
    refine dialCredsInsecure_split _ _ tc Htci ?_
    simp [List.filterMap_append, List.filterMap_cons, GrpcDialOpt.credsSetOf, hex, credsSetOf_noProxy]
  icases Hexc with (%Hex0 | ⟨%pc, %Hex1, #Hpc⟩)
  all_goals first | subst Hex0 | (obtain ⟨rfl, Hbundle⟩ := Hex1)
  · have Hdok : dialOk (kaOpts cfg ++ [GrpcDialOpt.resolvers [rb]] ++
        [.transportCreds tc, .streamInterceptor si, .unaryInterceptor ic] ++ [] ++
        List.replicate n .noProxy) rb := by
      rw [List.append_nil]; exact dialOk_noProxy _ rb n Hdok1
    iapply wp_fupd
    wp_apply wp_NewClient tgt o2 (kaOpts cfg ++ [GrpcDialOpt.resolvers [rb]] ++
        [.transportCreds tc, .streamInterceptor si, .unaryInterceptor ic] ++ [] ++
        List.replicate n .noProxy) rb etcdScheme (ep :: rest) clientRes (tokMdOk P) $$ [$Hgrpc Hrb]
      as %conn %err Hres
    · isplitr
      · iexact Htracing
      isplitr
      · iexact Hdo2
      isplitr
      · ipureintro; exact Hci [] rfl
      isplitr
      · ipureintro
        intro s hs
        unfold kaOpts at hs
        split at hs <;> simp [List.mem_replicate] at hs
      isplitl [Hrb]
      · iunfold dialTargetOk
        ileft
        iframe Hrb
        ipureintro; exact ⟨Hdok, Hpre⟩
      isplitr
      · rw [Hcr', credsOfDial_nil]
        iapply BigSepL.bigSepL_nil.2; itrivial
      iapply HdirG
    icases Hres with (⟨%Herr, Hfr, Hrel, -⟩ | %Herr)
    · ispecialize Hrel $$ Hfr
      imod fupd_mask_mono CoPset.subseteq_top $$ Hrel with ⟨#Hconn, #Hcc, #Hco⟩
      imodintro
      iapply HΦ
      iframe Hlt
      ileft
      isplitr
      · ipureintro; exact Herr
      have Hics : unaryIcsOf (kaOpts cfg ++ [GrpcDialOpt.resolvers [rb]] ++
          [.transportCreds tc, .streamInterceptor si, .unaryInterceptor ic] ++ [] ++
          List.replicate n .noProxy) = [ic] := by
        rw [unaryIcsOf_noProxy, List.append_nil, List.append_assoc, unaryIcsOf_kaOpts]; rfl
      rw [Hcr', Hics, credsOfDial_nil] at *
      isplitl []
      · unfold isEtcdConnG
        iexists ic
        iframe Hconn Hic
        unfold etcdConnStreamG
        iexists _, si
        iframe Hco Hsi
        ipureintro
        (try simp only [connOptsOf, streamIcOf_noProxy]) <;>
          (unfold streamIcOf kaOpts; split <;>
            simp [GrpcDialOpt.streamOf, List.filterMap_cons, List.filterMap_append])
      · iapply connTokOk_none conn _ P
        iexact Hcc
    · imodintro
      iapply HΦ
      iframe Hlt
      iright
      ipureintro
      refine ⟨Herr.1, fun h => Herr.2.2 ?_⟩
      refine ⟨?_, Hcr'.trans credsOfDial_nil, tc, ?_, Htci⟩
      · rw [Htgt, Ha]
        exact parseURL_hostTarget_plain _ _ _ (by unfold grpcSchemeOk; decide) Hne Hhost
          (h.2 ep List.mem_cons_self)
      · unfold kaOpts
        split <;> simp [List.filterMap_append, List.filterMap_cons, GrpcDialOpt.credsSetOf,
          credsSetOf_noProxy]
  · have Hdok : dialOk (kaOpts cfg ++ [GrpcDialOpt.resolvers [rb]] ++
        [.transportCreds tc, .streamInterceptor si, .unaryInterceptor ic] ++
        [GrpcDialOpt.perRPCCreds pc] ++ List.replicate n .noProxy) rb :=
      dialOk_noProxy _ rb n (dialOk_perRPCCreds _ rb pc Hdok1)
    iapply wp_fupd
    wp_apply wp_NewClient tgt o2 (kaOpts cfg ++ [GrpcDialOpt.resolvers [rb]] ++
        [.transportCreds tc, .streamInterceptor si, .unaryInterceptor ic] ++ [GrpcDialOpt.perRPCCreds pc] ++
        List.replicate n .noProxy) rb etcdScheme (ep :: rest) clientRes (tokMdOk P) $$ [$Hgrpc Hrb]
      as %conn %err Hres
    · isplitr
      · iexact Htracing
      isplitr
      · iexact Hdo2
      isplitr
      · ipureintro; exact Hci [GrpcDialOpt.perRPCCreds pc] rfl
      isplitr
      · ipureintro
        intro s hs
        unfold kaOpts at hs
        split at hs <;> simp [List.mem_replicate] at hs
      isplitl [Hrb]
      · iunfold dialTargetOk
        ileft
        iframe Hrb
        ipureintro; exact ⟨Hdok, Hpre⟩
      isplitr
      · rw [Hcr', show credsOfDial [GrpcDialOpt.perRPCCreds pc] = [pc] by simp [GrpcDialOpt.credsOf]]
        iapply BigSepL.bigSepL_singleton.2
        iexact Hpc
      iapply HdirG
    icases Hres with (⟨%Herr, Hfr, Hrel, -⟩ | %Herr)
    · ispecialize Hrel $$ Hfr
      imod fupd_mask_mono CoPset.subseteq_top $$ Hrel with ⟨#Hconn, #Hcc, #Hco⟩
      imodintro
      iapply HΦ
      iframe Hlt
      ileft
      isplitr
      · ipureintro; exact Herr
      have Hics : unaryIcsOf (kaOpts cfg ++ [GrpcDialOpt.resolvers [rb]] ++
          [.transportCreds tc, .streamInterceptor si, .unaryInterceptor ic] ++
          [GrpcDialOpt.perRPCCreds pc] ++ List.replicate n .noProxy) = [ic] := by
        rw [unaryIcsOf_noProxy, unaryIcsOf_perRPCCreds, List.append_assoc, unaryIcsOf_kaOpts]; rfl
      rw [Hcr', Hics, show credsOfDial [GrpcDialOpt.perRPCCreds pc] = [pc] by simp [GrpcDialOpt.credsOf]] at *
      isplitl []
      · unfold isEtcdConnG
        iexists ic
        iframe Hconn Hic
        unfold etcdConnStreamG
        iexists _, si
        iframe Hco Hsi
        ipureintro
        (try simp only [connOptsOf, streamIcOf_noProxy]) <;>
          (unfold streamIcOf kaOpts; split <;>
            simp [GrpcDialOpt.streamOf, List.filterMap_cons, List.filterMap_append])
      · iapply connTokOk_one conn pc P
        iexact Hcc
    · imodintro
      iapply HΦ
      iframe Hlt
      iright
      ipureintro; exact ⟨Herr.1, fun h => Hbundle h.1⟩

end proof

end EtcdGrove
end Perennial
