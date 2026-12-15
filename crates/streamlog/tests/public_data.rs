//! The programs of `public-data/` on the public data sets that `public-data/fetch.sh`
//! fetches (public-data/README.md). The data is not committed, so a program whose data has
//! not been fetched is skipped, and said so; where it has been, the results are held to
//! what the release of the data set gives.

use std::path::PathBuf;
use std::process::Command;

const BIN: &str = env!("CARGO_BIN_EXE_streamlog");

fn public_data() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../public-data")
}

/// Runs a program of `public-data/` if its data is in `cache/`; its standard output, or
/// `None` if the data has not been fetched.
fn run_if_fetched(program: &str, data: &str) -> Option<String> {
    let dir = public_data();
    if !dir.join("cache").join(data).exists() {
        eprintln!("skipped {program}: cache/{data} has not been fetched (sh public-data/fetch.sh)");
        return None;
    }
    let out = Command::new(BIN).arg("run").arg(dir.join(program)).output().unwrap();
    assert!(out.status.success(), "{program}: {}", String::from_utf8_lossy(&out.stderr));
    Some(String::from_utf8_lossy(&out.stdout).to_string())
}

#[test]
fn the_rdfs_closure_of_schema_org() {
    let Some(out) = run_if_fetched("rdfs-schemaorg.kl1", "schemaorg.tsv") else { return };
    assert_eq!(
        out,
        "hospital!{\"schema:CivicStructure\",\"schema:EmergencyService\",\"schema:LocalBusiness\",\
         \"schema:MedicalOrganization\",\"schema:Organization\",\"schema:Place\",\"schema:Thing\"}\npairs!3151\n"
    );
}
