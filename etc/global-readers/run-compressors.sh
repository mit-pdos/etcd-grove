#!/usr/bin/env bash
# Can a program of the deployments ask grpc for a compressor? google.golang.org/grpc/encoding/gzip's initializer, which the model
# leaves out (etc/omitted-inits.txt), registers one; notes/axiom-review/compressors/README.md says what follows from the answer.
#  - does a program reach a function that gives grpc a compressor's name, or grpc's server API that reads the names a client sent;
#  - does it write a field that holds such a name or a compressor, but in the functions of `copy`, which copy the name along?
# Asked of the entry points and of the package initializers. Registering a compressor (which gzip does) is not asked about.
# Arguments: `member` (etcd's deployment), `k8s` (the module examples/k8s/dist), `etcdmain` (etcd's own main).
D=github.com/mit-pdos/etcd-grove/examples; S=go.etcd.io/etcd/server/v3; g=google.golang.org/grpc; t=$g/internal/transport; dir=../../examples
case "$1" in
member) roots="$D/etcd/dist/server.MainDeployment,$D/etcd/dist/client.Orchestrator,$D/etcd/dist/client.NodeDeployment,$D/etcd/dist/readlaunch.Serve,$D/etcd/dist/readlaunch.Node"; pk="./etcd/..."
        inits="$D/etcd/dist/server.init,$D/etcd/dist/client.init,$D/etcd/dist/readlaunch.init" ;;
k8s) roots="$D/k8s/dist.MainDeployment,$D/k8s/dist.Orchestrator,$D/k8s/dist.NodeDeployment,$D/etcd/dist/server.MainDeployment"
     pk="./... $D/etcd/dist/server"; dir=$dir/k8s/dist
     inits="$D/k8s/dist.init" ;;
# embed.StartEtcd calls newTracingExporter only with --enable-distributed-tracing, which Args (etcdmain.go) does not give
etcdmain) roots="$S/etcdmain.Main"; pk="./etcd/... $S/etcdmain"; inits="$S/etcdmain.init"; cut=$S/embed.newTracingExporter ;;
*) echo "usage: $0 member|k8s|etcdmain"; exit 2 ;;
esac
cd "$(dirname "$0")" && export GOTOOLCHAIN=${GOTOOLCHAIN:-go1.27.3}
bin=$(mktemp) && trap 'rm -f "$bin"' EXIT && go build -o "$bin" . || exit 2
calls="$g.UseCompressor,$g.WithCompressor,$g.WithDecompressor,$g.RPCCompressor,$g.RPCDecompressor,$g.SetSendCompressor,$g.ClientSupportedCompressors"
stores="$g.CompressorCallOption.CompressorType,$g.callInfo.compressorName,$g.dialOptions.compressorV0,$g.dialOptions.dc,$g.serverOptions.cp,$g.serverOptions.dc,$t.CallHdr.SendCompress,$t.Stream.sendCompress,$t.Stream.recvCompress"
# Of a client: a stream's name from the call's or the connection's option. Of a server: the reply's from the request's. Of both: from the header.
copy="($g.CompressorCallOption).before,$g.newClientStreamWithParams,$g.newNonRetryClientStream,(*$t.http2Client).newStream,(*$t.ServerStream).SetSendCompress"
copy="$copy,(*$t.http2Client).operateHeaders,(*$t.http2Server).operateHeaders,(*$t.serverHandlerTransport).HandleStreams"
"$bin" -dir $dir -tags netgo,osusergo -roots "$roots,$inits" -cut "$cut" -controls "$g.SetSendCompressor,($g.CompressorCallOption).before" -except "$copy" -calls $calls -stores $stores $pk
