"""Combine the two pdfLaTeX outputs, retaining both sets of links and bookmarks.

Both documents use some of the same hyperref names. Resolve links and
bookmark actions within each document before appending its pages.
"""

from pathlib import Path

from pypdf import PdfReader, PdfWriter
from pypdf.generic import NameObject


def explicit(reader, holder, key, destinations):
    target = holder.get(key)
    if isinstance(target, str):
        holder[NameObject(key)] = destinations[target].dest_array


def bookmarks(reader, node, destinations):
    while node is not None:
        node = node.get_object()
        explicit(reader, node, "/Dest", destinations)
        if "/A" in node:
            explicit(reader, node["/A"].get_object(), "/D", destinations)
        if "/First" in node:
            bookmarks(reader, node["/First"], destinations)
        node = node.get("/Next")


def combine():
    root = Path(__file__).resolve().parent
    writer = PdfWriter()
    for filename, title, prefix in (
        ("charlier.pdf", "Article", None),
        ("supplement.pdf", "Formal supplement", "S"),
    ):
        reader = PdfReader(root / filename)
        start = len(writer.pages)
        if not start:
            keys = ("/Title", "/Keywords", "/Author", "/CreationDate", "/ModDate")
            metadata = {key: reader.metadata[key] for key in keys}
            metadata["/Subject"] = "Research article with a guide to the Lean proofs"
            writer.add_metadata(metadata)

        destinations = reader.named_destinations
        for page in reader.pages:
            for link in page.get("/Annots", []):
                link = link.get_object()
                explicit(reader, link, "/Dest", destinations)
                if "/A" in link:
                    explicit(reader, link["/A"].get_object(), "/D", destinations)
        outlines = reader.trailer["/Root"].get("/Outlines")
        if outlines is not None and "/First" in outlines.get_object():
            bookmarks(reader, outlines.get_object()["/First"], destinations)

        writer.append(reader, outline_item=title)
        writer.set_page_label(
            start, len(writer.pages) - 1, style="/D", prefix=prefix, start=1
        )

    writer.page_mode = "/UseOutlines"
    writer.write(root / "charlier-with-supplement.pdf")


if __name__ == "__main__":
    combine()
