import Lean
import Proof.net.http.AxiomsCore
import Proof.net.http.ReqContextInterimCore
import Proof.net.http.ServeNoConnProposal
import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.RenewErrCore
import Proof.github_com.xiang90.probing.NewHandler
import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.ImplOk
import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.NetErrCore
import Proof.k8s_io.apiserver.pkg.storage.feature.ImplOk
import Proof.go_etcd_io.etcd.server.v3.etcdserver.TransportErrEtcdCore
import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.logUnaryRequestStats
open Lean

def axSuffixes : List String := ["http.CloseIdleConnections_implOk", "http.Error_implOk", "http.Flush_implOk",
 "http.HandleFunc_implOk", "http.Handle_implOk", "http.NewServeMux_implOk", "http.ReadAll_any_okP",
 "http.ReadAll_resp_okP", "http.ReqBodyClose_implOk", "http.ReqContext_implOk", "http.RespCloseAny_implOk",
 "http.RespClose_implOk", "http.RespHeader_implOk", "http.ServerServe_implOk", "http.ServerServe_noConn_implOk",
 "http.bodyRead_implOk", "http.bodyStreamRead_implOk", "http.mux_handlerOk_okP", "http.requestTooLarge_implOk",
 "http.respRead_implOk", "http.respWriteHeader_implOk", "http.respWrite_implOk",
 "leasehttp.transportErr_notLeaseNotFoundP", "probing.NewHandler.implOk", "rafthttp.addPeerToProber.implOk",
 "rafthttp.netErrNotRemoved_okP", "defaultFeatureSupportChecker.CheckClient.implOk", "transportErrEtcdTree_okP",
 "v3rpc.logUnaryRequestStats.implOk",
 -- controls (intended four)
 "http.NewRequest_implOk", "http.ClientGet_implOk", "leasehttp.ClientDo.implOk", "transport.NewTimeoutTransport.implOk"]

def targetLast : List String := ["reqSaysRaw", "reqSendRaw", "reqRestRaw", "reqRestOf", "reqShape", "reqCtx",
  "reqStream", "reqStreamOf", "cancelFromDone", "reqRestP", "reqStreamP", "reqCtxP", "reqOwnP", "reqOwn", "reqRest",
  "reqCtxBgP", "reqCtxBg", "reqCtxRaw", "reqStreamRaw"]

def extRoots : List String := ["Init", "Lean", "Std", "Lake", "Iris", "Perennial", "PerennialMeta", "Batteries", "Qq", "Mathlib", "Aesop", "Plausible", "ProofWidgets", "ImportGraph", "LeanSearchClient"]

def isLocal (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => let m := env.header.moduleNames[i.toNat]!; !(extRoots.contains (m.getRoot.toString))
  | none => true

def endsWithStr (n : Name) (s : String) : Bool :=
  let ns := n.toString
  or (ns == s) (ns.endsWith ("." ++ s))

def isTarget (n : Name) : Bool :=
  let a := and (decide ((n.toString.splitOn "EtcdGrove.http.").length > 1)) (match n with | .str _ l => targetLast.contains l | _ => false)
  let b := or (or (n.toString.endsWith "HttpPreds.reqSaysRaw") (n.toString.endsWith "HttpPreds.reqSendRaw")) (or (n.toString.endsWith "HttpPreds.casesOn") (or (n.toString.endsWith "HttpPreds.rec") (n.toString.endsWith "HttpPreds.recOn")))
  or a (or b (decide ((n.toString.splitOn "WithContext").length > 1)))

partial def strip (mk : Name) (lits : List Name) (e : Expr) : Expr :=
  e.replace fun x =>
    if x.isAppOf mk then
      some (mkAppN x.getAppFn (x.getAppArgs.map fun a =>
        match a.getAppFn.constName? with
        | some c => if lits.contains c then mkConst `LITERAL_FIELD else strip mk lits a
        | none => strip mk lits a))
    else none

def main : IO Unit := do pure ()

#eval show CoreM Unit from do
  let env ← getEnv
  let hp := `Perennial.EtcdGrove.http.HttpPreds
  let mk := hp ++ `mk
  let saysO := `Perennial.EtcdGrove.http.reqSaysRaw
  let sendO := `Perennial.EtcdGrove.http.reqSendRaw
  unless env.contains hp && env.contains saysO && env.contains sendO do throwError "names?"
  let fields := getStructureFields env hp
  let idxs := [fields.findIdx? (· == `reqSaysRaw), fields.findIdx? (· == `reqSendRaw)].filterMap id
  IO.println s!"HttpPreds field idx of reqSaysRaw/reqSendRaw: {idxs}"
  -- all axioms
  let mut axs : Array Name := #[]
  for s in axSuffixes do
    let cands := env.constants.fold (init := #[]) fun acc n ci =>
      match ci with | .axiomInfo _ => if endsWithStr n s then acc.push n else acc | _ => acc
    if cands.size != 1 then IO.println s!"!! {s}: {cands}"
    axs := axs ++ cands
  let deps (ci : ConstantInfo) : Array Name × Bool := Id.run do
    let es : List Expr := match ci with
      | .defnInfo d => [ci.type, d.value]
      | .thmInfo _ => []
      | .opaqueInfo _ => [ci.type]
      | .inductInfo d => [ci.type] ++ d.ctors.filterMap (fun c => (env.find? c).map (·.type))
      | _ => [ci.type]
    let mut out : Array Name := #[]
    let mut rawProj := false
    for e in es do
      let e' := strip mk [saysO, sendO] e
      out := out ++ e'.getUsedConstants
      if (e'.find? fun x => match x with | .proj s i _ => s == hp && idxs.contains i | _ => false).isSome then rawProj := true
    return (out, rawProj)
  for a in axs do
    let mut parent : Std.HashMap Name Name := {}
    let mut seen : Std.HashSet Name := {}
    let mut q : Array Name := #[a]
    let mut hits : Array Name := #[]
    let mut i := 0
    let mut litPreds := false
    while i < q.size do
      let n := q[i]!
      i := i + 1
      let some ci := env.find? n | continue
      if n != a && !isLocal env n then continue
      let (ds, rp) := deps ci
      if rp then hits := hits.push (n ++ `RAWPROJ)
      for d in ds do
        if d == `LITERAL_FIELD then litPreds := true
        if !seen.contains d then
          seen := seen.insert d
          parent := parent.insert d n
          if isTarget d then hits := hits.push d
          q := q.push d
    let chain (t : Name) : String := Id.run do
      let mut s := t.toString
      let mut c := t
      let mut k := 0
      while k < 40 do
        k := k + 1
        match parent.get? c with
        | some p => s := p.toString ++ " -> " ++ s; c := p; if p == a then break
        | none => break
      return s
    let chMods : List Name := [`Code.net.http.chunk0, `Proof.net.http.AxiomsCore, `Proof.net.http.Boundary, `Proof.net.http.Interp,
      `Proof.net.http.InterpAll, `Proof.net.http.Preds, `Proof.net.http.TransportErrPreds, `Proof.net.http.WitCli,
      `Proof.net.http.WitErr, `Proof.net.http.WithContextCancel, `TrustedCode.net.http,
      `Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.ClientDo, `Proof.go_etcd_io.etcd.server.v3.etcdserver.Link]
    let mut inCh : Array Name := #[]
    for n in seen.toArray do
      match env.getModuleIdxFor? n with
      | some mi => if chMods.contains env.header.moduleNames[mi.toNat]! then inCh := inCh.push n
      | none => pure ()
    IO.println s!"=== {a}  (httpPredsLit's req fields present as literal args: {litPreds}; HttpPreds reached: {seen.contains hp}; walked {i})"
    IO.println s!"   reached in changed modules ({inCh.size}): {inCh.qsort (·.toString < ·.toString)}"
    for h in inCh do
      if or (h.toString.endsWith "HttpPreds") (or (h.toString.endsWith "WithContext.impl") (decide (inCh.size < 6))) then
        IO.println s!"   CH {h} via {chain h}"
    for h in hits do
      IO.println s!"   HIT {h}\n      via {chain h}"
