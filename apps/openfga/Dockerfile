# The service as a container: one program and the store that it reads. Build it from the root of the repository:
#   docker build -f apps/openfga/Dockerfile -t streamlog-fga .
FROM rust:1.85-alpine AS build
WORKDIR /src
COPY . .
# Nothing is fetched: the only foreign package, `loom`, serves the model check and is in no program.
RUN sed -i '/^loom = /d' crates/streamlog-pim/Cargo.toml && cargo build --release --offline -p streamlog-fga

FROM scratch
COPY --from=build /src/target/release/streamlog-fga /streamlog-fga
# An example. Put your own folder in its place, as compose.yaml does it.
COPY apps/openfga/example /store
USER 65534:65534
EXPOSE 7071
# It writes nothing, so it may be ended at any moment.
STOPSIGNAL SIGKILL
ENTRYPOINT ["/streamlog-fga"]
CMD ["serve", "/store/files.fga.yaml", "--listen", "0.0.0.0:7071"]
