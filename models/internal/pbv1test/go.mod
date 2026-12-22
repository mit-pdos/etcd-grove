// The evidence of the model of github.com/golang/protobuf v1.5.4's proto (models/golang-protobuf;
// models/README.md, "The protobuf model"): this go.mod builds the tests against the real v1.5.4;
// run.sh builds the same tests against the model (models/golang-protobuf/gomodel.py). The messages
// are etcd's (go.etcd.io/etcd/api/v3's etcdserverpb, protoc-gen-go v2 messages, as the pinned
// fork's), merged by the real google.golang.org/protobuf v1.36.12 in both builds.
module models.lab/internal/pbv1test

go 1.27

require (
	github.com/golang/protobuf v1.5.4
	go.etcd.io/etcd/api/v3 v3.7.4
	google.golang.org/protobuf v1.36.12
)

require (
	github.com/grpc-ecosystem/grpc-gateway/v2 v2.29.0 // indirect
	golang.org/x/net v0.62.0 // indirect
	golang.org/x/sys v0.49.0 // indirect
	golang.org/x/text v0.43.0 // indirect
	google.golang.org/genproto/googleapis/api v0.0.0-20260803160001-6ac0973c030d // indirect
	google.golang.org/genproto/googleapis/rpc v0.0.0-20260803160001-6ac0973c030d // indirect
	google.golang.org/grpc v1.83.2 // indirect
)
