# Unary gRPC context, statement check for #102

`grpcRunCtx ci` gains `metadata.outgoingCtxOkC ci`. A handler can use that fact to forward a call. The party supplying the context must now establish it. Forgetting the new conjunct gives the old context. The reverse direction needs evidence about outgoing metadata.

**The kernel accepted 309 of 326 matched linking statements by replaying their old proofs in the new environment.** Replay stopped for 17 at one of the five changed axiom rows below. No old axiom was added. This checks that the 309 statements still hold. It does **not** show that each new statement implies its old version, or that the other 17 are unprovable.

* `grpc.Server.Serve.wp_proof`
* `grpc_prometheus.ServerMetrics.InitializeMetrics.implOk`
* `grpc_prometheus.ServerMetrics.StreamServerInterceptor.implOk`
* `grpc_prometheus.ServerMetrics.UnaryServerInterceptor.implOk`
* `otelgrpc.NewServerHandler.implOk`

[Results](results.txt) give each statement and the first axiom reached on a blocked path. [Uses](uses.txt) give every direct mention of a blocked theorem in the new scan, including proof terms. Two have no direct user there.

* **`v3rpc.client_port_mediated`** includes `v3rpc.Server.spec` and the client port table's handler specifications. The handler specifications now take the stronger run context.
* **`etcd_dist.Serve_dist.specOff_of_kvNR`** takes `Serve_dist.kvNR.law` and uses the server construction and serving proofs. That law reaches the context through `grpcRunNRMd`.

## Scope

This is the author's check. The two inputs are Git **trees** of staged sources, old `35c7fbb0c01886f84029d2a3d191f0718d3753aa` and new `6b7f45dac170532a3063b8ba51bce5d6dc352044`. Source blobs matched for all 5,714 old and 5,712 new modules in the reverse import closure of `Proof.google_golang_org.grpc.InvGrpcBase` within the project's Spec and Proof directories. The context was the only named public definition with a changed expression hash among matching declarations there. Two private tactic macros changed too. Unrelated proofs, comment changes and files outside the closure are outside this comparison.

The old tree alone has `ForwardContractsLinked` and `ForwardTxnResultLinked`. Three of its 329 affected linking statements therefore have no match and are excluded from 326, namely `grpcproxy.proxyContexts_of_chain`, `grpcproxy.routes_pre` and `grpcproxy.started_at_members`. The new tree adds `outgoingCtxOkC_of_runCtx` in the base module.

The scan reads compiled declarations, including private parts. It follows references in types and definition bodies to `grpcRunCtx` in both builds. It counts named `Perennial` theorems excluding internal details, in modules whose last component starts with `Link` or `Results` or ends with `Linked`, `Results` or `TopLevelRobustness`. Counts include generated lemmas. This direct declaration walk does not expand a class name into its fields. In particular, the QuePaxa `GrpcSpecs` constructor and recursor mention affected types. The walk makes no claim about statements reached only by opening that class.

`Replay` reads each selected **old** type and proof, recursively copying affected definitions and proofs under `Old`. It uses current declarations for other references. It refuses to copy axioms. Lean checks each copied declaration synchronously. The additional metadata obligation and the five trusted rows need their own review.

## Replay

Use fully built old and new worktrees with the pinned toolchain. Set `packet` to this directory's absolute path and `old` to the old worktree. Run from the new tree. Planning uses both Git objects. To plan on a separate host, copy the scratch directory to the new build host after the Python step. Set `OLD_TREE` and `NEW_TREE` to equivalent saved revisions if needed.

```bash
d=.x/proxy-ctx-walk
mkdir -p "$d"
for src in "$packet"/*.{lean,py,sh}.txt; do
    cp "$src" "$d/$(basename "$src" .txt)"
done
python3 -B "$d/plan.py"
bash "$d/check.sh" "$old"
diff -u "$packet/results.txt" "$d/results.txt"
diff -u "$packet/uses.txt" "$d/uses.txt"
```

The scratch directory retains the source manifests, paths to the changed definition, axiom lists, unmatched names and checker log.
