module n1b4pinrereview

go 1.27

require (
	go.etcd.io/etcd/api/v3 v3.6.0
	google.golang.org/protobuf v1.36.12
)

require (
	github.com/golang/protobuf v1.5.4 // indirect
	github.com/grpc-ecosystem/grpc-gateway/v2 v2.31.0 // indirect
	golang.org/x/net v0.59.0 // indirect
	golang.org/x/sys v0.48.0 // indirect
	golang.org/x/text v0.42.0 // indirect
	google.golang.org/genproto/googleapis/api v0.0.0-20260928230214-8a89bd6388cc // indirect
	google.golang.org/genproto/googleapis/rpc v0.0.0-20260928230214-8a89bd6388cc // indirect
	google.golang.org/grpc v1.84.0 // indirect
)

// The pinned etcd (etc/goose.py's project `etcd`, 18ab647b0), checked out by etc/goose.py.
// Override with `go mod edit -replace go.etcd.io/etcd/api/v3=<checkout>/api` elsewhere.
replace go.etcd.io/etcd/api/v3 => /shared/etcd-grove/.lake/go-src/etcd/api
